/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Access
import VerifiedCC.Target.StackProbed
import VerifiedCCSpec.Target.X64.Lift

/-!
# The register classifier against Kraken (milestone 11, S1b1)

`Instr.regWrites` (`VerifiedCC/Target/StackProbed.lean`) lists the
general-purpose registers an instruction may write. This file proves it
against Kraken's semantics, and states how the `StackProbed` forms move
`%rsp`:

* `Good Q e`: every successor state the effect tree `e` can end in
  satisfies `Q`; a fault, an unimplemented outcome and a denied access
  satisfy it vacuously (`Good.out` reads it off an `Out` outcome under any
  permissions). Unlike `WpF` (`Wp.lean`), which also pins down the faults
  for code emission produces, it makes no claim about how a step fails,
  so it can state partial correctness for any instruction; whether it
  holds depends on `Q` (the preservation theorems below prove it under
  their classifier and continuation premises).
* `Inv r v d`: register `r` holds `v`.
* `keeps_<op>` for each of Kraken's 75 operations, `keeps_op`,
  `keeps_avx`, `Instr.keeps`, `Directive.keeps` and `Directives.keeps`:
  a register the classifier omits keeps its value along every successor
  (`next`, and `jmp` for a branch). `step_keeps`: the same for one step
  of an executable, from an `Out` outcome.
* `sub_rsp_moves`, `add_rsp_moves`, `call_rsp_moves`, `ret_rsp_moves`:
  `sub rsp, k` and `add rsp, k` leave `%rsp` at its old value less or
  plus `k`; a direct or register `call` continues with `%rsp` 8 lower;
  `ret` continues with it 8 higher. All of these are equalities of
  64-bit values, modulo `2^64`; `GrowStep` and `RspSafe` impose their
  further conditions on the forms, not these theorems.
* `call_push`: a direct or register `call` requests the fetch, then the
  write of its return address as eight bytes at the old `%rsp` less 8;
  only if both are granted does it store and jump to its target.
* `probe_access`: after the fetch check, the probe requests one logical
  data access, the load of its operand at `%rsp`; only if it is granted
  does it continue, with the general-purpose registers unchanged.
  The load's bytes are one span unless they wrap past `2^64 - 1`.

Not TRUSTED: the theorems are about Kraken's semantics as pinned, and the
criterion they serve is the untrusted one; S1b2's guarantee uses them.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace VerifiedCC.Proof.Emit.RegWrites

open VerifiedCC.Target VerifiedCC.Target.X64

/-- Every successor state the effect tree can end in satisfies `Q`; a
fault or an unimplemented outcome satisfies it vacuously. -/
def Good (Q : MachineState → Prop) : Effects → Prop
  | .done s => Q s
  | @Kraken.Effects.undefined _ α _ ret => ∀ a : α, Good Q (ret a)
  | .require_read_access _ ok => Good Q (ok ())
  | .require_write_access _ ok => Good Q (ok ())
  | .require_exec_access _ ok => Good Q (ok ())
  | _ => True

theorem Good.out {Q : MachineState → Prop} {P : Perms} {e : Effects} {o : Outcome MachineData}
    (hg : Good Q e) (ho : Out P e o) : ∀ s, o = .next s → Q s := by
  induction ho with
  | done s => intro s' h; cases h; exact hg
  | undefined ret a _ ih => exact ih (hg a)
  | readOk _ _ ih | writeOk _ _ ih | execOk _ _ ih => exact ih hg
  | _ => intro _ h; cases h

/-! ## The register invariant -/

/-- The register `r` holds `v`. -/
def Inv (r : Reg64) (v : BitVec 64) (d : MachineData) : Prop := d.regs.get64 r = v

variable {Q : MachineState → Prop} {r : Reg64} {v : BitVec 64}

theorem base_eq_reg64 {w : Width} (r' : Reg w) : r'.base = Reg.reg64 r' := by
  cases r' <;> rfl

theorem Inv.set {d : MachineData} (h : Inv r v d) {w : Width} (r' : Reg w) (hr : Reg.reg64 r' ≠ r)
    (x : w.type) : Inv r v { d with regs := d.regs.set r' x } := by
  unfold Inv at *
  cases r' with
  | low R =>
    have hr' : R ≠ r := hr
    cases w <;> simp only [Reg64s.set] <;> rw [get64_set64_other _ (Ne.symm hr')] <;> exact h
  | ah | bh | ch | dh => simp only [Reg64s.set]; rw [get64_set64_other _ (Ne.symm (by rw [base_eq_reg64]; exact hr))]; exact h

theorem Inv.setReg {d : MachineData} (h : Inv r v d) {w : Width} (r' : Reg w) (hr : Reg.reg64 r' ≠ r)
    (x : w.type) : Inv r v (d.setReg r' x) := h.set r' hr x

theorem Inv.set64 {d : MachineData} (h : Inv r v d) {R : Reg64} (hr : R ≠ r) (x : BitVec 64) :
    Inv r v { d with regs := d.regs.set64 R x } := by
  unfold Inv at *; rw [get64_set64_other _ (Ne.symm hr)]; exact h

theorem good_access {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (hacc : ∀ span ok, Good Q (ok ()) → Good Q (acc span ok)) {addr : BitVec 64} {bytes : UInt64}
    {ok : Unit → Effects} (h : Good Q (ok ())) : Good Q (Kraken.require_access acc addr bytes ok) := by
  dsimp only [Kraken.require_access]; split
  · exact hacc _ _ h
  · exact hacc _ _ (hacc _ _ h)

theorem good_read {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} (h : Good Q (ok ())) :
    Good Q (Kraken.require_access Kraken.Effects.require_read_access addr bytes ok) :=
  good_access (acc := Kraken.Effects.require_read_access) (fun _ _ h => h) h

theorem good_write {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} (h : Good Q (ok ())) :
    Good Q (Kraken.require_access Kraken.Effects.require_write_access addr bytes ok) :=
  good_access (acc := Kraken.Effects.require_write_access) (fun _ _ h => h) h

theorem Inv.set64₂ {d : MachineData} (h : Inv r v d) {R S : Reg64} (hR : R ≠ r) (hS : S ≠ r)
    (x y : BitVec 64) : Inv r v { d with regs := (d.regs.set64 R x).set64 S y } := by
  unfold Inv at *; rw [get64_set64_other _ (Ne.symm hS), get64_set64_other _ (Ne.symm hR)]; exact h

theorem Inv.status {d : MachineData} (h : Inv r v d) (st : StatusFlags) :
    Inv r v { d with status := st } := h

theorem good_load {s : MachineData} (hs : Inv r v s) {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (s.load addr w ret) := by
  unfold MachineData.load
  refine good_read ?_
  split
  · exact h _ _ hs
  · trivial

theorem good_store {s : MachineData} (hs : Inv r v s) {addr : BitVec 64} {w : Width} {x : w.type}
    {ret : MachineData → Effects} (h : ∀ d, Inv r v d → Good Q (ret d)) :
    Good Q (s.store addr x ret) := by
  unfold MachineData.store
  refine good_write ?_
  split
  · exact h _ hs
  · trivial

theorem good_undefined {α : Type} [Kraken.NondetSupportingType α] {ret : α → Effects}
    (h : ∀ a, Good Q (ret a)) : Good Q (Kraken.Effects.undefined ret) := h

section
variable [Kraken.Labels] [SymbolResolver] [AddressSize]

theorem good_rm {s : MachineData} (hs : Inv r v s) {w : Width} (o : RegOrMem w) {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (o.interp s p ret) := by
  cases o with
  | reg => exact h _ _ hs
  | mem a => exact good_load hs h

theorem good_operand {s : MachineData} (hs : Inv r v s) {w : Width} (o : Operand w) {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (o.interp s p ret) := by
  cases o with
  | regOrMem rm => exact good_rm hs rm h
  | imm => exact h _ _ hs

theorem good_rrm {s : MachineData} (hs : Inv r v s) (o : RelRegOrMem) {p : Std.Rco Int64}
    {ret : BitVec 64 → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (o.interp s p ret) := by
  cases o with
  | rel => exact h _ _ hs
  | reg => exact h _ _ hs
  | mem a => exact good_load hs h

theorem good_set {s : MachineData} (hs : Inv r v s) {w : Width} (d : Dst w) (hd : r ∉ RegOrMem.regDst d)
    {x : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects} (h : ∀ d, Inv r v d → Good Q (ret d)) :
    Good Q (s.set d x p ret) := by
  cases d with
  | reg r' =>
    refine h _ (hs.setReg r' ?_ x)
    intro he; exact hd (by simp [RegOrMem.regDst, he])
  | mem a => exact good_store hs h

theorem good_reg {s : MachineData} (hs : Inv r v s) {w : Width} (o : Reg w) {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (o.interp s p ret) := h _ _ hs

theorem good_loadAvx {s : MachineData} (hs : Inv r v s) {addr : BitVec 64} {w : AvxWidth} {c : Bool}
    {ret : w.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (s.loadAvx addr w ret c) := by
  unfold MachineData.loadAvx
  split
  · trivial
  · refine good_read ?_
    split
    · exact h _ _ hs
    · trivial

theorem good_storeAvx {s : MachineData} (hs : Inv r v s) {addr : BitVec 64} {w : AvxWidth} {x : w.type}
    {c : Bool} {ret : MachineData → Effects} (h : ∀ d, Inv r v d → Good Q (ret d)) :
    Good Q (s.storeAvx addr x ret c) := by
  unfold MachineData.storeAvx
  split
  · trivial
  · refine good_write ?_
    split
    · exact h _ hs
    · trivial

theorem Inv.stepString {d : MachineData} (h : Inv r v d) {R : Reg64} (hR : R ≠ r) (n : Int) :
    Inv r v (d.stepString R n) := h.set (Reg.low R _) (by exact hR) _

theorem good_repeatString {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s next, Inv r v s → (∀ d, Inv r v d → Good Q (next d)) → Good Q (step s next))
    (hc : Reg64.rcx ≠ r) {next : MachineData → Effects} (hn : ∀ d, Inv r v d → Good Q (next d)) :
    ∀ (count : Nat) (s : MachineData), Inv r v s → Good Q (MachineData.repeatString step count s next)
  | 0, _, hs => hn _ hs
  | count + 1, _, hs =>
    hstep _ _ hs (fun _ hd => good_repeatString hstep hc hn count _ (hd.stepString hc _))

theorem Inv.foldl_stepString {rs : List Reg64} (hrs : r ∉ rs) :
    ∀ {d : MachineData}, Inv r v d → Inv r v (rs.foldl (fun s R => s.stepString R 0) d) := by
  induction rs with
  | nil => intro _ h; exact h
  | cons R rs ih =>
    intro _ h
    simp only [List.mem_cons, not_or] at hrs
    exact ih hrs.2 (h.stepString (Ne.symm hrs.1) 0)

theorem good_repString {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    (hstep : ∀ s next, Inv r v s → (∀ d, Inv r v d → Good Q (next d)) → Good Q (step s next))
    (hrs : r ∉ Reg64.rcx :: rs) {s : MachineData} (hs : Inv r v s) {next : MachineData → Effects}
    (hn : ∀ d, Inv r v d → Good Q (next d)) : Good Q (MachineData.repString step rs s next) := by
  have hc : Reg64.rcx ≠ r := fun h => hrs (h ▸ List.mem_cons_self ..)
  unfold MachineData.repString
  dsimp only
  split
  · intro c
    dsimp only
    split
    · exact hn _ (hs.foldl_stepString hrs)
    · exact hn _ hs
  · exact good_repeatString hstep hc hn _ _ hs

theorem good_bitTest {s : MachineData} (hs : Inv r v s) {w : Width} (dst : Dst w) (src : Operand w)
    {p : Std.Rco Int64} {update : Option (Bool → Bool)} (hd : update ≠ none → r ∉ RegOrMem.regDst dst)
    {next : MachineData → Effects} (hn : ∀ d, Inv r v d → Good Q (next d)) :
    Good Q (s.bitTest dst src p update next) := by
  unfold MachineData.bitTest
  refine good_operand hs src (fun b d hd' => ?_)
  cases update with
  | none =>
    dsimp only
    split
    · exact good_load hd' (fun _ _ _ _ => hn _ hd')
    · exact good_rm hd' _ (fun _ _ _ _ => hn _ hd')
  | some f =>
    dsimp only
    split
    · exact good_load hd' (fun _ _ h _ => good_store h (fun _ h => hn _ h))
    · exact good_rm hd' _ (fun _ _ h _ => good_set h dst (hd (by simp)) (fun _ h => hn _ h))

theorem Inv.zmms {d : MachineData} (h : Inv r v d) (z : RegZmms) : Inv r v { d with zmms := z } := h

theorem Inv.setAvxReg {d : MachineData} (h : Inv r v d) {w : AvxWidth} (a : AvxReg w) (x : w.type) :
    Inv r v (d.setAvxReg a x) := h

theorem Inv.setAvxLegacyReg {d : MachineData} (h : Inv r v d) {w : AvxWidth} (a : AvxReg w) (x : w.type) :
    Inv r v (d.setAvxLegacyReg a x) := h

theorem good_avxrm {s : MachineData} (hs : Inv r v s) {w : AvxWidth} (o : AvxRegOrMem w) {p : Std.Rco Int64}
    {c : Bool} {ret : w.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (o.interp s p ret c) := by
  cases o with
  | avx => exact h _ _ hs
  | mem => exact good_loadAvx hs h

theorem good_setAvx {s : MachineData} (hs : Inv r v s) {w : AvxWidth} (d : AvxDst w) {x : w.type}
    {p : Std.Rco Int64} {c : Bool} {ret : MachineData → Effects} (h : ∀ d, Inv r v d → Good Q (ret d)) :
    Good Q (s.setAvx d x p ret c) := by
  cases d with
  | avx a => exact h _ (hs.setAvxReg a x)
  | mem => exact good_storeAvx hs h

theorem good_setAvxLegacy {s : MachineData} (hs : Inv r v s) {w : AvxWidth} (d : AvxDst w) {x : w.type}
    {p : Std.Rco Int64} {c : Bool} {ret : MachineData → Effects} (h : ∀ d, Inv r v d → Good Q (ret d)) :
    Good Q (s.setAvxLegacy d x p ret c) := by
  cases d with
  | avx a => exact h _ (hs.setAvxLegacyReg a x)
  | mem => exact good_storeAvx hs h

theorem good_interpScalar {s : MachineData} (hs : Inv r v s) (src : AvxRegOrMem .W128) (n : Width)
    {p : Std.Rco Int64} {ret : n.type → MachineData → Effects} (h : ∀ x d, Inv r v d → Good Q (ret x d)) :
    Good Q (src.interpScalar n s p ret) := by
  cases src with
  | avx => exact h _ _ hs
  | mem a => exact good_rm hs (.mem a) h

theorem good_movScalar {s : MachineData} (hs : Inv r v s) (n : Width) (dst : AvxDst .W128)
    (src : AvxRegOrMem .W128) {p : Std.Rco Int64} {next : MachineData → Effects}
    (hn : ∀ d, Inv r v d → Good Q (next d)) : Good Q (s.movScalar n dst src p next) := by
  unfold MachineData.movScalar
  split
  · exact hn _ (hs.setAvxLegacyReg _ _)
  · exact good_rm hs _ fun _ _ h => hn _ (h.setAvxLegacyReg _ _)
  · exact good_set hs _ (by simp [RegOrMem.regDst]) hn
  · exact good_rm hs _ fun _ _ h => good_set h _ (by simp [RegOrMem.regDst]) hn

theorem good_sseScalar {s : MachineData} (hs : Inv r v s) (n m : Width) (dst : AvxReg .W128)
    (src : AvxRegOrMem .W128) (op : m.type → n.type → m.type) {p : Std.Rco Int64}
    {next : MachineData → Effects} (hn : ∀ d, Inv r v d → Good Q (next d)) :
    Good Q (s.sseScalar n m dst src op p next) :=
  good_interpScalar hs src n fun _ _ h => hn _ (h.setAvxLegacyReg _ _)

theorem good_vexFmaScalar {s : MachineData} (hs : Inv r v s) (n : Width) (dst src2 : AvxReg .W128)
    (src3 : AvxRegOrMem .W128) (op : n.type → n.type → n.type → n.type) {p : Std.Rco Int64}
    {next : MachineData → Effects} (hn : ∀ d, Inv r v d → Good Q (next d)) :
    Good Q (s.vexFmaScalar n dst src2 src3 op p next) :=
  good_interpScalar hs src3 n fun _ _ h => hn _ (h.setAvxReg _ _)

end

/-! ## Operations -/

/-- One step of the search for a `Good` proof. -/
syntax "good_step" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| good_step) => `(tactic| first
      | with_reducible assumption
      | focus (intro h; subst h; refine absurd ?_ hr; simp [Operation.regWrites, AvxOperation.regWrites, Reg.reg64, RegOrMem.regDst]; done)
      | focus (intro h; refine absurd ?_ hr; simp_all [Operation.regWrites, AvxOperation.regWrites, Reg.reg64, RegOrMem.regDst]; done)
      | focus (intro h; subst h; refine absurd ?_ hr; cases w <;> simp_all (config := { decide := true }) [Operation.regWrites, AvxOperation.regWrites, Reg.reg64, RegOrMem.regDst]; done)
      | focus (intro h; subst h; refine absurd ?_ hr; split <;> simp_all (config := { decide := true }) [Operation.regWrites, AvxOperation.regWrites, Reg.reg64, RegOrMem.regDst]; done)
      | (intro)
      | split
      | (dsimp only)
      | (apply hn)
      | (apply hj)
      | (with_reducible apply good_operand (r := r) (v := v))
      | (with_reducible apply good_rm (r := r) (v := v))
      | (with_reducible apply good_rrm (r := r) (v := v))
      | (with_reducible apply good_reg (r := r) (v := v))
      | (with_reducible apply good_loadAvx (r := r) (v := v))
      | (with_reducible apply good_storeAvx (r := r) (v := v))
      | (with_reducible apply good_repString (r := r) (v := v))
      | (apply Inv.stepString (r := r) (v := v))
      | (apply Inv.set64₂ (r := r) (v := v))
      | (with_reducible apply good_bitTest (r := r) (v := v))
      | (with_reducible apply good_avxrm (r := r) (v := v))
      | (with_reducible apply good_setAvx (r := r) (v := v))
      | (with_reducible apply good_setAvxLegacy (r := r) (v := v))
      | (with_reducible apply good_interpScalar (r := r) (v := v))
      | (with_reducible apply good_movScalar (r := r) (v := v))
      | (with_reducible apply good_sseScalar (r := r) (v := v))
      | (with_reducible apply good_vexFmaScalar (r := r) (v := v))
      | (refine Inv.zmms (r := r) (v := v) ?_ _)
      | (with_reducible apply good_load (r := r) (v := v))
      | (with_reducible apply good_store (r := r) (v := v))
      | (with_reducible apply good_undefined)
      | (with_reducible apply good_set (r := r) (v := v))
      | (apply Inv.setReg (r := r) (v := v))
      | (apply Inv.set64 (r := r) (v := v))
      | (apply Inv.set (r := r) (v := v))
      | (refine Inv.status (r := r) (v := v) ?_ _)
      | exact trivial
      | assumption)

section
variable [Kraken.Labels] [SymbolResolver] [AddressSize]

theorem keeps_mov {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.mov (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.mov (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_movsx {w : Width} {w' : Width} (a0 : Dst w) (a1 : RegOrMem w')
    (hr : r ∉ Operation.regWrites (Operation.movsx (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.movsx (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_movzx {w : Width} {w' : Width} (a0 : Dst w) (a1 : RegOrMem w')
    (hr : r ∉ Operation.regWrites (Operation.movzx (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.movzx (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_push {w : Width} (a0 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.push (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.push (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_pop {w : Width} (a0 : Dst w)
    (hr : r ∉ Operation.regWrites (Operation.pop (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.pop (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_leave {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.leave (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.leave (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_setcc {w : Width} (a0 : CondCode) (a1 : Dst w)
    (hr : r ∉ Operation.regWrites (Operation.setcc (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.setcc (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cmovcc {w : Width} (a0 : CondCode) (a1 : Reg w) (a2 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.cmovcc (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cmovcc (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cbw {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.cbw (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cbw (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cwd {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.cwd (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cwd (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_movs {w : Width} (a0 : Bool)
    (hr : r ∉ Operation.regWrites (Operation.movs (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.movs (w := w) a0) p s next jmp) := by
  have hsi : Reg64.rsi ≠ r := by
    intro h; subst h; exact hr (by cases a0 <;> simp [Operation.regWrites])
  have hdi : Reg64.rdi ≠ r := by
    intro h; subst h; exact hr (by cases a0 <;> simp [Operation.regWrites])
  have step : ∀ (delta : Int) (s' : MachineData) (k : MachineData → Effects), Inv r v s' →
      (∀ d, Inv r v d → Good Q (k d)) →
      Good Q (s'.load (s'.stringPtr .rsi) w fun x s => s.store (s.stringPtr .rdi) x fun s =>
        k ((s.stepString .rsi delta).stepString .rdi delta)) :=
    fun _ _ _ hs' hk => good_load hs' fun _ _ hd => good_store hd fun _ hd =>
      hk _ ((hd.stepString hsi _).stepString hdi _)
  cases a0 with
  | false => exact step _ _ _ hs hn
  | true =>
    refine good_repString (fun _ _ hs' hk => step _ _ _ hs' hk) ?_ hs hn
    intro h; exact hr (by simp_all [Operation.regWrites])

theorem keeps_stos {w : Width} (a0 : Bool)
    (hr : r ∉ Operation.regWrites (Operation.stos (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.stos (w := w) a0) p s next jmp) := by
  have hdi : Reg64.rdi ≠ r := by
    intro h; subst h; exact hr (by cases a0 <;> simp [Operation.regWrites])
  have step : ∀ (delta : Int) (s' : MachineData) (k : MachineData → Effects), Inv r v s' →
      (∀ d, Inv r v d → Good Q (k d)) →
      Good Q (s'.store (s'.stringPtr .rdi) (s'.regs.get (.low .rax w)) fun s =>
        k (s.stepString .rdi delta)) :=
    fun _ _ _ hs' hk => good_store hs' fun _ hd => hk _ (hd.stepString hdi _)
  cases a0 with
  | false => exact step _ _ _ hs hn
  | true =>
    refine good_repString (fun _ _ hs' hk => step _ _ _ hs' hk) ?_ hs hn
    intro h; exact hr (by simp_all [Operation.regWrites])

theorem keeps_lea {w : Width} (a0 : Reg w) (a1 : AddrExpr)
    (hr : r ∉ Operation.regWrites (Operation.lea (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.lea (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_add {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.add (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.add (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_adc {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.adc (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.adc (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_adcx {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.adcx (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.adcx (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_adox {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.adox (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.adox (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_inc {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.inc (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.inc (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_dec {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.dec (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.dec (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_neg {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.neg (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.neg (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_sub {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.sub (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.sub (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_sbb {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.sbb (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.sbb (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cmp {w : Width} (a0 : RegOrMem w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.cmp (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cmp (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_mul {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.mul (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.mul (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_mulx {w : Width} (a0 : Reg w) (a1 : Reg w) (a2 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.mulx (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.mulx (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_imul1 {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.imul1 (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.imul1 (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_imul {w : Width} (a0 : Option (Dst w)) (a1 : RegOrMem w) (a2 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.imul (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.imul (w := w) a0 a1 a2) p s next jmp) := by
  cases a0 <;> simp only [Operation.interp] <;> repeat good_step

theorem keeps_div {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.div (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.div (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_idiv {w : Width} (a0 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.idiv (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.idiv (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_test {w : Width} (a0 : RegOrMem w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.test (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.test (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_and {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.and (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.and (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_not {w : Width} (a0 : Dst w)
    (hr : r ∉ Operation.regWrites (Operation.not (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.not (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_or {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.or (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.or (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_xor {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.xor (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.xor (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_shl {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.shl (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.shl (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_shr {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.shr (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.shr (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_sar {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.sar (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.sar (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_shld {w : Width} (a0 : Dst w) (a1 : Reg w) (a2 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.shld (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.shld (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_shrd {w : Width} (a0 : Dst w) (a1 : Reg w) (a2 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.shrd (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.shrd (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_rol {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.rol (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.rol (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_ror {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.ror (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.ror (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_rcl {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.rcl (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.rcl (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_rcr {w : Width} (a0 : Dst w) (a1 : ShiftCountExpr)
    (hr : r ∉ Operation.regWrites (Operation.rcr (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.rcr (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_bswap {w : Width} (a0 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.bswap (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.bswap (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_tzcnt {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.tzcnt (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.tzcnt (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_lzcnt {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.lzcnt (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.lzcnt (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_bsf {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.bsf (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.bsf (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_bsr {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.bsr (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.bsr (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_popcnt {w : Width} (a0 : Reg w) (a1 : RegOrMem w)
    (hr : r ∉ Operation.regWrites (Operation.popcnt (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.popcnt (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_bt {w : Width} (a0 : RegOrMem w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.bt (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.bt (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_bts {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.bts (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.bts (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_btr {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.btr (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.btr (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_btc {w : Width} (a0 : Dst w) (a1 : Operand w)
    (hr : r ∉ Operation.regWrites (Operation.btc (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.btc (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_xchg {w : Width} (a0 : Dst w) (a1 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.xchg (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.xchg (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_xadd {w : Width} (a0 : Dst w) (a1 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.xadd (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.xadd (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cmpxchg {w : Width} (a0 : Dst w) (a1 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.cmpxchg (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cmpxchg (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cmpxchg16b {w : Width} (a0 : AddrExpr)
    (hr : r ∉ Operation.regWrites (Operation.cmpxchg16b (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cmpxchg16b (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_rorx {w : Width} (a0 : Reg w) (a1 : RegOrMem w) (a2 : ConstExpr)
    (hr : r ∉ Operation.regWrites (Operation.rorx (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.rorx (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_shlx {w : Width} (a0 : Reg w) (a1 : RegOrMem w) (a2 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.shlx (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.shlx (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_shrx {w : Width} (a0 : Reg w) (a1 : RegOrMem w) (a2 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.shrx (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.shrx (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_sarx {w : Width} (a0 : Reg w) (a1 : RegOrMem w) (a2 : Reg w)
    (hr : r ∉ Operation.regWrites (Operation.sarx (w := w) a0 a1 a2)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.sarx (w := w) a0 a1 a2) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_cld {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.cld (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.cld (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_std {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.std (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.std (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_jcc {w : Width} (a0 : CondCode) (a1 : Label)
    (hr : r ∉ Operation.regWrites (Operation.jcc (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.jcc (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_jrcxz {w : Width} (a0 : Label)
    (hr : r ∉ Operation.regWrites (Operation.jrcxz (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.jrcxz (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_jmp {w : Width} (a0 : RelRegOrMem) (a1 : Bool)
    (hr : r ∉ Operation.regWrites (Operation.jmp (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.jmp (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_call {w : Width} (a0 : RelRegOrMem) (a1 : Bool)
    (hr : r ∉ Operation.regWrites (Operation.call (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.call (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_ret {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.ret (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.ret (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_ud2 {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.ud2 (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.ud2 (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_hlt {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.hlt (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.hlt (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_endbr64 {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.endbr64 (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.endbr64 (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_nop {w : Width} (a0 : Nat)
    (hr : r ∉ Operation.regWrites (Operation.nop (w := w) a0)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.nop (w := w) a0) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_nopalign {w : Width} (a0 : Nat) (a1 : Option Nat)
    (hr : r ∉ Operation.regWrites (Operation.nopalign (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.nopalign (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_prefetch {w : Width} (a0 : PrefetchLevel) (a1 : AddrExpr)
    (hr : r ∉ Operation.regWrites (Operation.prefetch (w := w) a0 a1)) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.prefetch (w := w) a0 a1) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

theorem keeps_mfence {w : Width}
    (hr : r ∉ Operation.regWrites (Operation.mfence (w := w) )) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp (Operation.mfence (w := w) ) p s next jmp) := by
  simp only [Operation.interp]; repeat good_step

/-- An AVX operation keeps every general-purpose register its classifier omits. -/
theorem keeps_avx {w : AvxWidth} (op : AvxOperation w)
    (hr : r ∉ AvxOperation.regWrites op) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (hn : ∀ d, Inv r v d → Good Q (next d)) :
    Good Q (op.interp p s next) := by
  cases op
  case movups => simp only [AvxOperation.interp]; repeat good_step
  case vmovups => simp only [AvxOperation.interp]; repeat good_step
  case movaps => simp only [AvxOperation.interp]; repeat good_step
  case vmovaps => simp only [AvxOperation.interp]; repeat good_step
  case movapd => simp only [AvxOperation.interp]; repeat good_step
  case vmovdqa => simp only [AvxOperation.interp]; repeat good_step
  case subps => simp only [AvxOperation.interp]; repeat good_step
  case addps => simp only [AvxOperation.interp]; repeat good_step
  case andps => simp only [AvxOperation.interp]; repeat good_step
  case andpd => simp only [AvxOperation.interp]; repeat good_step
  case andnps => simp only [AvxOperation.interp]; repeat good_step
  case andnpd => simp only [AvxOperation.interp]; repeat good_step
  case orps => simp only [AvxOperation.interp]; repeat good_step
  case orpd => simp only [AvxOperation.interp]; repeat good_step
  case xorps => simp only [AvxOperation.interp]; repeat good_step
  case xorpd => simp only [AvxOperation.interp]; repeat good_step
  case movdqu => simp only [AvxOperation.interp]; repeat good_step
  case movdqa => simp only [AvxOperation.interp]; repeat good_step
  case paddd => simp only [AvxOperation.interp]; repeat good_step
  case pand => simp only [AvxOperation.interp]; repeat good_step
  case pandn => simp only [AvxOperation.interp]; repeat good_step
  case por => simp only [AvxOperation.interp]; repeat good_step
  case pxor => simp only [AvxOperation.interp]; repeat good_step
  case pshufb => simp only [AvxOperation.interp]; repeat good_step
  case pshufd => simp only [AvxOperation.interp]; repeat good_step
  case palignr => simp only [AvxOperation.interp]; repeat good_step
  case pblendw => simp only [AvxOperation.interp]; repeat good_step
  case movIn => simp only [AvxOperation.interp]; repeat good_step
  case movOut => simp only [AvxOperation.interp]; repeat good_step
  case movq => simp only [AvxOperation.interp]; repeat good_step
  case movss => simp only [AvxOperation.interp]; repeat good_step
  case movsd => simp only [AvxOperation.interp]; repeat good_step
  case addss => simp only [AvxOperation.interp]; repeat good_step
  case addsd => simp only [AvxOperation.interp]; repeat good_step
  case subss => simp only [AvxOperation.interp]; repeat good_step
  case subsd => simp only [AvxOperation.interp]; repeat good_step
  case mulss => simp only [AvxOperation.interp]; repeat good_step
  case mulsd => simp only [AvxOperation.interp]; repeat good_step
  case divss => simp only [AvxOperation.interp]; repeat good_step
  case divsd => simp only [AvxOperation.interp]; repeat good_step
  case sqrtss => simp only [AvxOperation.interp]; repeat good_step
  case sqrtsd => simp only [AvxOperation.interp]; repeat good_step
  case minss => simp only [AvxOperation.interp]; repeat good_step
  case minsd => simp only [AvxOperation.interp]; repeat good_step
  case maxss => simp only [AvxOperation.interp]; repeat good_step
  case maxsd => simp only [AvxOperation.interp]; repeat good_step
  case cvtss2sd => simp only [AvxOperation.interp]; repeat good_step
  case cvtsd2ss => simp only [AvxOperation.interp]; repeat good_step
  case ucomiss => simp only [AvxOperation.interp]; repeat good_step
  case ucomisd => simp only [AvxOperation.interp]; repeat good_step
  case comiss => simp only [AvxOperation.interp]; repeat good_step
  case comisd => simp only [AvxOperation.interp]; repeat good_step
  case cvtsi2ss => simp only [AvxOperation.interp]; repeat good_step
  case cvtsi2sd => simp only [AvxOperation.interp]; repeat good_step
  case cvttss2si => simp only [AvxOperation.interp]; repeat good_step
  case cvttsd2si => simp only [AvxOperation.interp]; repeat good_step
  case vmovdqu => simp only [AvxOperation.interp]; repeat good_step
  case vmovIn => simp only [AvxOperation.interp]; repeat good_step
  case vmovOut => simp only [AvxOperation.interp]; repeat good_step
  case vmovq => simp only [AvxOperation.interp]; repeat good_step
  case vzeroupper => simp only [AvxOperation.interp]; repeat good_step
  case vfmadd132ss => simp only [AvxOperation.interp]; repeat good_step
  case vfmadd132sd => simp only [AvxOperation.interp]; repeat good_step
  case vfmadd213ss => simp only [AvxOperation.interp]; repeat good_step
  case vfmadd213sd => simp only [AvxOperation.interp]; repeat good_step
  case vfmadd231ss => simp only [AvxOperation.interp]; repeat good_step
  case vfmadd231sd => simp only [AvxOperation.interp]; repeat good_step
  case vfmsub132ss => simp only [AvxOperation.interp]; repeat good_step
  case vfmsub132sd => simp only [AvxOperation.interp]; repeat good_step
  case vfmsub213ss => simp only [AvxOperation.interp]; repeat good_step
  case vfmsub213sd => simp only [AvxOperation.interp]; repeat good_step
  case vfmsub231ss => simp only [AvxOperation.interp]; repeat good_step
  case vfmsub231sd => simp only [AvxOperation.interp]; repeat good_step
  case vfnmadd132ss => simp only [AvxOperation.interp]; repeat good_step
  case vfnmadd132sd => simp only [AvxOperation.interp]; repeat good_step
  case vfnmadd213ss => simp only [AvxOperation.interp]; repeat good_step
  case vfnmadd213sd => simp only [AvxOperation.interp]; repeat good_step
  case vfnmadd231ss => simp only [AvxOperation.interp]; repeat good_step
  case vfnmadd231sd => simp only [AvxOperation.interp]; repeat good_step
  case vfnmsub132ss => simp only [AvxOperation.interp]; repeat good_step
  case vfnmsub132sd => simp only [AvxOperation.interp]; repeat good_step
  case vfnmsub213ss => simp only [AvxOperation.interp]; repeat good_step
  case vfnmsub213sd => simp only [AvxOperation.interp]; repeat good_step
  case vfnmsub231ss => simp only [AvxOperation.interp]; repeat good_step
  case vfnmsub231sd => simp only [AvxOperation.interp]; repeat good_step
  case sha256rnds2 => simp only [AvxOperation.interp]; repeat good_step
  case sha256msg1 => simp only [AvxOperation.interp]; repeat good_step
  case sha256msg2 => simp only [AvxOperation.interp]; repeat good_step
  case vmovdqu32 => simp only [AvxOperation.interp]; repeat good_step
  case vmovdqa32 => simp only [AvxOperation.interp]; repeat good_step
  case vpaddd => simp only [AvxOperation.interp]; repeat good_step
  case vprord => simp only [AvxOperation.interp]; repeat good_step
  case vpsrld => simp only [AvxOperation.interp]; repeat good_step
  case vpternlogd => simp only [AvxOperation.interp]; repeat good_step
  case vpshufb => simp only [AvxOperation.interp]; repeat good_step
  case vshufps => simp only [AvxOperation.interp]; repeat good_step
  case vpermi2q => simp only [AvxOperation.interp]; repeat good_step
  case vpermi2d => simp only [AvxOperation.interp]; repeat good_step
  case vinserti64x4 => simp only [AvxOperation.interp]; repeat good_step

/-- An operation keeps every general-purpose register its classifier omits. -/
theorem keeps_op {w : Width} (op : Operation w)
    (hr : r ∉ Operation.regWrites op) (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (Operation.interp op p s next jmp) := by
  cases op
  case mov => exact keeps_mov (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case movsx => exact keeps_movsx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case movzx => exact keeps_movzx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case push => exact keeps_push (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case pop => exact keeps_pop (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case leave => exact keeps_leave (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case setcc => exact keeps_setcc (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cmovcc => exact keeps_cmovcc (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cbw => exact keeps_cbw (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cwd => exact keeps_cwd (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case movs => exact keeps_movs (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case stos => exact keeps_stos (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case lea => exact keeps_lea (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case add => exact keeps_add (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case adc => exact keeps_adc (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case adcx => exact keeps_adcx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case adox => exact keeps_adox (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case inc => exact keeps_inc (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case dec => exact keeps_dec (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case neg => exact keeps_neg (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case sub => exact keeps_sub (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case sbb => exact keeps_sbb (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cmp => exact keeps_cmp (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case mul => exact keeps_mul (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case mulx => exact keeps_mulx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case imul1 => exact keeps_imul1 (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case imul => exact keeps_imul (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case div => exact keeps_div (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case idiv => exact keeps_idiv (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case test => exact keeps_test (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case and => exact keeps_and (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case not => exact keeps_not (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case or => exact keeps_or (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case xor => exact keeps_xor (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case shl => exact keeps_shl (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case shr => exact keeps_shr (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case sar => exact keeps_sar (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case shld => exact keeps_shld (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case shrd => exact keeps_shrd (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case rol => exact keeps_rol (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case ror => exact keeps_ror (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case rcl => exact keeps_rcl (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case rcr => exact keeps_rcr (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case bswap => exact keeps_bswap (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case tzcnt => exact keeps_tzcnt (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case lzcnt => exact keeps_lzcnt (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case bsf => exact keeps_bsf (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case bsr => exact keeps_bsr (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case popcnt => exact keeps_popcnt (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case bt => exact keeps_bt (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case bts => exact keeps_bts (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case btr => exact keeps_btr (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case btc => exact keeps_btc (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case xchg => exact keeps_xchg (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case xadd => exact keeps_xadd (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cmpxchg => exact keeps_cmpxchg (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cmpxchg16b => exact keeps_cmpxchg16b (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case rorx => exact keeps_rorx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case shlx => exact keeps_shlx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case shrx => exact keeps_shrx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case sarx => exact keeps_sarx (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case cld => exact keeps_cld (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case std => exact keeps_std (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case jcc => exact keeps_jcc (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case jrcxz => exact keeps_jrcxz (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case jmp => exact keeps_jmp (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case call => exact keeps_call (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case ret => exact keeps_ret (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case ud2 => exact keeps_ud2 (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case hlt => exact keeps_hlt (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case endbr64 => exact keeps_endbr64 (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case nop => exact keeps_nop (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case nopalign => exact keeps_nopalign (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case prefetch => exact keeps_prefetch (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..
  case mfence => exact keeps_mfence (hr := hr) (hs := hs) (hn := hn) (hj := hj) ..

end

/-! ## Instructions, directives and steps -/

/-- An instruction keeps every general-purpose register `Instr.regWrites`
omits, along each of its successors. -/
theorem Instr.keeps [Kraken.Labels] [SymbolResolver] (i : Instr) (hr : r ∉ Instr.regWrites i)
    (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (i.interp s p next jmp) := by
  cases i with
  | regular a o op _ =>
    letI : AddressSize := ⟨a⟩
    exact keeps_op op hr s hs p next jmp hn hj
  | avx a o op =>
    letI : AddressSize := ⟨a⟩
    exact keeps_avx op hr s hs p next hn

/-- A directive whose instruction, if any, omits `r` keeps `r`. -/
theorem Directive.keeps [Kraken.Labels] [SymbolResolver] (d : Directive)
    (hr : ∀ i, d = .instr i → r ∉ Instr.regWrites i)
    (s : MachineData) (hs : Inv r v s) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv r v d → Good Q (next d)) (hj : ∀ t d, Inv r v d → Good Q (jmp t d)) :
    Good Q (d.interp s p next jmp) := by
  cases d with
  | label => exact hn _ hs
  | instr i => exact Instr.keeps i (hr i rfl) s hs p next jmp hn hj
  | byteArray bs =>
    simp only [Directive.interp]
    split
    · exact hn _ hs
    · trivial
  | word bytes _ =>
    cases bytes with
    | zero => exact hn _ hs
    | succ => trivial

theorem Directives.keeps [Kraken.Labels] [SymbolResolver] :
    ∀ (ds : List (Kraken.Sized Directive)),
    (∀ d ∈ ds, ∀ i, d.directive = .instr i → r ∉ Instr.regWrites i) →
    ∀ (s : MachineData), Inv r v s → ∀ (pc : Int64) (ret : Int64 → MachineData → Effects),
    (∀ t d, Inv r v d → Good Q (ret t d)) → Good Q (Directives.interp ds s pc ret)
  | [], _, _, hs, _, _, hret => hret _ _ hs
  | ⟨d, sz⟩ :: ds, hds, s, hs, pc, ret, hret => by
    simp only [Directives.interp]
    exact Directive.keeps d (hds _ (List.mem_cons_self ..)) s hs _ _ _
      (fun _ hd => Directives.keeps ds (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) _ hd _ _ hret)
      hret

/-- **The classifier is sound against Kraken.** If no instruction among the
directives at the program counter writes `r` by `Instr.regWrites`, every
successor state of the step holds `r` unchanged. -/
theorem step_keeps (e : Executable) (P : Perms) (st st' : MachineState) {r : Reg64}
    (hr : ∀ d ∈ e.directivesAtAddress st.pc, ∀ i, d.directive = .instr i → r ∉ Instr.regWrites i)
    (ho : Out P (e.step st .done) (.next st')) :
    st'.data.regs.get64 r = st.data.regs.get64 r := by
  have hg : Good (fun t : MachineState => t.data.regs.get64 r = st.data.regs.get64 r)
      (e.step st .done) := by
    letI := e.labels
    letI := e.resolver
    exact Directives.keeps (Q := fun t : MachineState => t.data.regs.get64 r = st.data.regs.get64 r)
      (v := st.data.regs.get64 r) _ hr st.data rfl _ _ (fun _ _ hd => hd)
  exact hg.out ho st' rfl


/-! ## How `%rsp` moves

The forms `RspSafe`, `GrowStep` and `Probe` name (`Target/StackProbed.lean`),
at the 64-bit address size their definitions fix. -/

section
variable [Kraken.Labels] [SymbolResolver]

/-- `sub rsp, k` (the `GrowStep` form) leaves `%rsp` at its old value
less `k`. -/
theorem sub_rsp_moves (k : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv .rsp (s.regs.get64 .rsp - k.toBitVec) d → Good Q (next d)) :
    Good Q ((Instr.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k))) false).interp
      s p next jmp) := by
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  apply hn
  simp only [Inv, MachineData.setReg, set_low64, get_low64, get64_set64_same, ConstExpr.interp!]
  simp [Width.bits]

/-- `add rsp, k` (the `RspSafe` form) leaves `%rsp` at its old value
plus `k`. -/
theorem add_rsp_moves (k : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hn : ∀ d, Inv .rsp (k.toBitVec + s.regs.get64 .rsp) d → Good Q (next d)) :
    Good Q ((Instr.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 k))) false).interp
      s p next jmp) := by
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  apply hn
  simp only [Inv, MachineData.setReg, set_low64, get_low64, get64_set64_same, ConstExpr.interp!]
  simp [Width.bits]

/-- A direct or register `call` (the `RspSafe` forms) continues with
`%rsp` at its old value less 8 (modulo `2^64`); `call_push` states the
store of the return address there. -/
theorem call_rsp_moves (t : RelRegOrMem) (ht : ∀ a, t ≠ .mem a) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hj : ∀ x d, Inv .rsp (s.regs.get64 .rsp - 8) d → Good Q (jmp x d)) :
    Good Q ((Instr.regular .W64 .W64 (.call t false) false).interp s p next jmp) := by
  cases t with
  | mem a => exact absurd rfl (ht a)
  | rel | reg =>
    simp only [Instr.interp, Operation.interp, RelRegOrMem.interp]
    refine good_store (r := .rsp) (v := s.regs.get64 .rsp - 8) ?_ (fun d hd => hj _ _ hd)
    simp only [Inv, get64_set64_same]; rfl

/-- **A call's push.** A direct or register `call` first requests the
fetch, then, if that is granted, requests the write of and stores its
return address (the end of the instruction,
`p.upper`) as eight bytes at the old `%rsp` less 8, with `%rsp` already
set there, and, if the write is granted, jumps to its target: for `call` of a label, the end of the
instruction plus the displacement; for `call` of a register, the register's
value before the decrement. -/
theorem call_push (t : RelRegOrMem) (ht : ∀ a, t ≠ .mem a) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    ∃ a : BitVec 64,
      (∀ c, t = .rel c → a = (p.upper + c.interp! p).toBitVec) ∧
      (∀ r, t = .reg r → a = s.regs.get r) ∧
      (Instr.regular .W64 .W64 (.call t false) false).interp s p next jmp =
        Kraken.Effects.require_exec_access p (fun _ =>
          ({ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } : MachineData).store
            (s.regs.get64 .rsp - 8) (w := .W64) p.upper.toBitVec (jmp (.ofBitVec a))) := by
  cases t with
  | mem a => exact absurd rfl (ht a)
  | rel c =>
    refine ⟨(p.upper + c.interp! p).toBitVec, ?_, ?_, ?_⟩
    · intro c' h; cases h; rfl
    · intro r h; cases h
    · simp only [Instr.interp, Operation.interp, RelRegOrMem.interp]
      rfl
  | reg r =>
    refine ⟨s.regs.get r, ?_, ?_, ?_⟩
    · intro c h; cases h
    · intro r' h; cases h; rfl
    · simp only [Instr.interp, Operation.interp, RelRegOrMem.interp]
      rfl

/-- `ret` continues with `%rsp` at its old value plus 8, on every
successful outcome. The address it jumps to (the return address it
loads) is `wp_ret`'s statement (`Instr.lean`), not this one. -/
theorem ret_rsp_moves (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (hj : ∀ x d, Inv .rsp (s.regs.get64 .rsp + 8) d → Good Q (jmp x d)) :
    Good Q ((Instr.regular .W64 .W64 .ret false).interp s p next jmp) := by
  simp only [Instr.interp, Operation.interp]
  refine good_load (r := .rsp) (v := s.regs.get64 .rsp) rfl (fun _ d _ => hj _ _ ?_)
  simp only [Inv, get64_set64_same]

theorem eaddr_rspTop (s : MachineData) (p : Std.Rco Int64) : eaddr s rspTop p = s.regs.get64 .rsp := by
  simp only [eaddr, MachineData.linear, AddrExpr.interp, rspTop, ConstExpr.interp!, BitVec.toAddressSize,
    BitVec.take, BitVec.signed, Width.bits, Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt]
  simp [Int64.toInt]

/-- **The probe's one data access is its load at `%rsp`.** A `Probe`
(`cmp [rsp], imm`, of any operand width) first requests the fetch, then,
if that is granted, requests the load of its operand's bytes at `%rsp` (`MachineData.load`, one logical
load: a single span of reads unless the bytes wrap past `2^64 - 1`), and
only if the read is granted continues to `next` with the registers and the
memory the load left, only the status flags changed. -/
theorem probe_access {w : Width} (imm : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    ∃ f : w.type → MachineData → Effects,
      (Instr.regular .W64 w (.cmp (.mem rspTop) (.imm imm)) false).interp s p next jmp =
        Kraken.Effects.require_exec_access p (fun _ => s.load (s.regs.get64 .rsp) w f) ∧
      ∀ x d, ∃ st, f x d = next { d with status := st } := by
  apply Exists.intro
  constructor
  · simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp]
    rw [← eaddr_rspTop s p]
    rfl
  · intro _ _; exact ⟨_, rfl⟩

end

end VerifiedCC.Proof.Emit.RegWrites
