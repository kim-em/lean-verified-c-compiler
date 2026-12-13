/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv

/-!
# Calls in, and the prologue's fault

* **`pfault`** (`emitSim_pfault`): at the label of a function whose frame
  does not fit above the stack's bottom (`PFault`), the prologue's probes
  (`grow`: `sub rsp, k; cmp byte [rsp], 0`, steps of at most
  `guardSize`) read mapped stack bytes until one lands in the guard, which
  is at least `guardSize` bytes (`GuardBig`, a hypothesis: lane G3 adds it
  to the loader assumption), and faults there: every path of the open
  process reaches its permitted `fault`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-- The guard is at least `guardSize` (4096) bytes: a probe at most
`guardSize` bytes below a stack byte lands in the stack or the guard (a
hypothesis: lane G3 adds it to the statement or the loader). -/
def GuardBig (E : ECtx) : Prop := E.I.base.guardLo + 4096 ≤ E.I.base.stackLo

/-! ## Runs that fault -/

variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}

/-- A run of the open process all of whose paths fault is a big step of
a faulted source. -/
theorem evI_fault_of_oreach {E : ECtx} :
    ∀ {n : Nat} {t : MachineState}, OReach E.I ctl h (fun _ => False) n t →
      EvI E.tgt E.src (Match E) .fault (.run t ctl h)
  | _, _, .done hq => hq.elim
  | _, t, .step (n := n) h₁ h₂ h₃ => by
    refine EvI.mk (fun hf => by simp [ECtx.tgt, Open.lts] at hf) (fun _ => .inl ?_) (fun l t' hs => ?_)
    · obtain ⟨t', ht'⟩ := h₃; exact ⟨none, t', ht'⟩
    · obtain ⟨rfl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨rfl, .inl trivial⟩
      · exact .inr ⟨rfl, .inr (evI_fault_of_oreach (h₂ s' hs))⟩

/-- The first directive of placed runnable code, an instruction. -/
theorem oreach_head {Q : MachineState → Prop} {n j : Nat} {c : Kraken.Sized Directive}
    {cs : List (Kraken.Sized Directive)} {s : MachineState} {F : Fault → Prop} {i : _root_.Instr}
    (hG : ExeGood I.base) (hP : PlacedAt I.base j (c :: cs)) (hR : ORunnable I ctl j (c :: cs))
    (hi : c.directive = .instr i) (hpc : s.pc = I.base.exe.addrOf j)
    (hF : ∀ f, F f → GuardFault I.base s.data.dmem f ∧ StackInstr i)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base s.data.dmem F (OReach I ctl h Q n)
        (Directive.interp c.directive s.data ⟨s.pc, I.base.exe.addrOf (j + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (j + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    OReach I ctl h Q (n + 1) s := by
  obtain ⟨hc, -⟩ := hP.cons
  obtain ⟨hk, -⟩ := hR.cons
  rcases hk with ⟨i', hi', hk⟩ | hz
  · rw [hi] at hi'; cases hi'
    exact OReach.instr hG hk hpc hF (by rw [← hi]; exact hw)
  · exact absurd hz (Nat.pos_iff_ne_zero.mp (hG.instrSized c (List.mem_of_getElem? hc) i hi))

section probe
variable [Kraken.Labels] [SymbolResolver] {J : X64.Image} {F : Fault → Prop} {Q : MachineState → Prop}
  {s : MachineData} {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `sub rsp, n` (any resolver). -/
theorem wp_subRsp' {n : Nat} (hp : J.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → WpF J s.dmem F Q (next d)) :
    WpF J s.dmem F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- The stack probe `cmp byte [rsp], 0` (any resolver): flags only. -/
theorem wp_probe' {bs : List (BitVec 8)} (hp : J.canExec p)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = some bs)
    (hn : ∀ st, WpF J s.dmem F Q (next { s with status := st })) :
    WpF J s.dmem F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, Nat.add_zero, loadInt_some hr]
  exact hn _

theorem wp_probe_none' (hp : J.canExec p)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noRead (accSpan (s.regs.get64 .rsp) 1))) :
    WpF J s.dmem F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  simp only [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact wp_read_none _ _ hr htop hf _

end probe

theorem atReg_rsp0 : atReg .rsp 0 = Ad .rsp 0 := by simpa using atReg_eq .rsp 0

theorem stackInstr_probe : StackInstr (.regular .W64 .W8 (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))) false) := by
  rw [atReg_rsp0]
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, OnStack, Ad, Operand.addrs,
    RegOrMem.addrs]

/-- **One step of the stack probe** `sub rsp, k; cmp byte [rsp], 0` from
`rsp = r` in the stack, `0 < k ≤ guardSize`: the probe faults in the guard
when `r - k` is below the stack, and otherwise the run continues from the
next directive with `rsp = r - k` and memory unchanged. -/
theorem growStep_run {M j k : Nat} {rest : List (Kraken.Sized Directive)} {s : MachineState}
    (hG : ExeGood I.base) (hgb : I.base.guardLo + 4096 ≤ I.base.stackLo)
    (hP : PlacedAt I.base j (sized (growStep k) ++ rest)) (hR : ORunnable I ctl j (sized (growStep k) ++ rest))
    (hpc : s.pc = I.base.exe.addrOf j) (hsh : MemShape I s.data.dmem)
    (hk0 : 0 < k) (hk : k ≤ 4096)
    (hlo : I.base.stackLo ≤ (s.data.regs.get64 .rsp).toNat) (htop : (s.data.regs.get64 .rsp).toNat < I.base.top)
    (hcont : I.base.stackLo ≤ (s.data.regs.get64 .rsp).toNat - k → ∀ s' : MachineState,
      s'.pc = I.base.exe.addrOf (j + 2) → (s'.data.regs.get64 .rsp).toNat = (s.data.regs.get64 .rsp).toNat - k →
      s'.data.dmem = s.data.dmem → OReach I ctl h (fun _ => False) M s') :
    OReach I ctl h (fun _ => False) (M + 2) s := by
  letI := I.base.exe.labels; letI := I.base.exe.resolver
  have hsz : sized (growStep k) ++ rest =
      ⟨i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat k)))), dirSize (i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat k)))))⟩ ::
      ⟨i64 (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))), dirSize (i64 (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))))⟩ ::
      rest := rfl
  rw [hsz] at hP hR
  obtain ⟨hc0, hP1⟩ := hP.cons
  obtain ⟨hk0', hR1⟩ := hR.cons
  have hex0 : I.base.canExec ⟨I.base.exe.addrOf j, I.base.exe.addrOf (j + 1)⟩ := by
    rcases hk0' with ⟨i, hi, hk⟩ | hz
    · exact hk.at_.exec
    · exact absurd hz (Nat.pos_iff_ne_zero.mp (hG.instrSized _ (List.mem_of_getElem? hc0) _ rfl))
  have hr4 : 4096 ≤ (s.data.regs.get64 .rsp).toNat := by omega
  refine oreach_head (F := fun _ => False) hG (by rw [← hsz]; rw [hsz]; exact hP) (by exact hR) rfl hpc
    (fun f hf => hf.elim) ?_
  rw [hpc]
  refine wp_subRsp' hex0 fun d hd => ?_
  obtain ⟨hdr, hdm, hdf⟩ := hd
  simp only [WpF]
  -- the probe
  have hrsp : (d.regs.get64 .rsp).toNat = (s.data.regs.get64 .rsp).toNat - k := by
    rw [hdr, get64_set64_same, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hc1, hP2⟩ := hP1.cons
  obtain ⟨hk1', hR2⟩ := hR1.cons
  have hex1 : I.base.canExec ⟨I.base.exe.addrOf (j + 1), I.base.exe.addrOf (j + 1 + 1)⟩ := by
    rcases hk1' with ⟨i, hi, hk⟩ | hz
    · exact hk.at_.exec
    · exact absurd hz (Nat.pos_iff_ne_zero.mp (hG.instrSized _ (List.mem_of_getElem? hc1) _ rfl))
  by_cases hin : I.base.stackLo ≤ (s.data.regs.get64 .rsp).toNat - k
  · -- mapped: the run continues
    have hmapd : (byte d.dmem (d.regs.get64 .rsp).toNat).isSome := by
      rw [hdm, hrsp]; exact hsh.2.1 _ (by omega) (by omega)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (readBytes_isSome (m := byte d.dmem) (a := (d.regs.get64 .rsp).toNat) (n := 1) fun i hi => by
        rw [show i = 0 by omega, Nat.add_zero]; exact hmapd)
    refine oreach_head (F := fun _ => False) (n := M) hG hP1 hR1 rfl rfl (fun f hf => hf.elim) ?_
    simp only []
    rw [atReg_rsp0]
    refine wp_probe' hex1 hbs fun st => ?_
    simp only [WpF]
    exact hcont hin _ (by simp) (by simpa using hrsp) (by simpa using hdm)
  · -- in the guard: the probe faults
    have hnone : byte d.dmem (d.regs.get64 .rsp).toNat = none := by
      rw [hdm, hrsp]; exact hsh.1 _ (by omega) (by omega)
    have hrb : readBytes (byte d.dmem) (d.regs.get64 .rsp).toNat 1 = none := by
      simp [readBytes, hnone]
    refine (oreach_head (n := M) (F := fun f => f = .noRead (accSpan (d.regs.get64 .rsp) 1)) hG hP1 hR1 rfl rfl
      (fun f hf => ⟨?_, stackInstr_probe⟩) ?_).mono (fun _ h => h) (by omega)
    · subst hf
      refine ⟨(d.regs.get64 .rsp).toNat, Nat.le_refl _, ?_, hnone, fun b h1 h2 =>
        absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _), by rw [hrsp]; omega, by rw [hrsp]; omega⟩
      rw [accSpan_upper]
      have : (d.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
      omega
    · simp only []
      rw [atReg_rsp0]
      exact wp_probe_none' hex1 hrb (by rw [hdm]; exact hsh.2.2) rfl

theorem sized_growStep_length (k : Nat) : (sized (growStep k)).length = 2 := rfl

/-- **The prologue's growth faults** when the frame does not fit: from
`rsp = r` in the stack with `r < stackLo + n`, every path of `grow n`
(then anything) reaches the permitted fault. -/
theorem grow_fault (hG : ExeGood I.base) (hgb : I.base.guardLo + 4096 ≤ I.base.stackLo) :
    ∀ (n j : Nat) (rest : List (Kraken.Sized Directive)) (s : MachineState),
      PlacedAt I.base j (sized (grow n) ++ rest) → ORunnable I ctl j (sized (grow n) ++ rest) →
      s.pc = I.base.exe.addrOf j → MemShape I s.data.dmem →
      I.base.stackLo ≤ (s.data.regs.get64 .rsp).toNat → (s.data.regs.get64 .rsp).toNat < I.base.top →
      (s.data.regs.get64 .rsp).toNat < I.base.stackLo + n →
      OReach I ctl h (fun _ => False) (grow n).length s
  | n, j, rest, s, hP, hR, hpc, hsh, hlo, htop, hlt => by
    rw [grow] at hP hR ⊢
    split
    · rename_i hle
      simp only [hle, dite_true] at hP hR
      split
      · omega
      · rename_i h0
        simp only [h0, ite_false] at hP hR
        have := growStep_run (h := h) (M := 0) hG hgb hP hR hpc hsh (by omega) (by unfold guardSize at hle; omega) hlo htop
          (fun hin => by omega)
        simpa [growStep] using this
    · rename_i hle
      simp only [hle, dite_false] at hP hR
      rw [sized_append, List.append_assoc] at hP hR
      have hP2 := hP.append.2
      have hR2 := hR.append.2
      rw [sized_growStep_length] at hP2 hR2
      have := growStep_run (h := h) (M := (grow (n - guardSize)).length) hG hgb hP hR hpc hsh (by unfold guardSize; omega)
        (by unfold guardSize; omega) hlo htop fun hin s' hpc' hrsp' hdm' =>
          grow_fault hG hgb (n - guardSize) (j + 2) rest s' hP2 hR2 hpc' (by rw [hdm']; exact hsh)
            (by rw [hrsp']; unfold guardSize at hin; exact hin) (by rw [hrsp']; omega)
            (by rw [hrsp']; unfold guardSize at hle ⊢; omega)
      rw [List.length_append, show (growStep guardSize).length = 2 from rfl]
      exact this.mono (fun _ h => h) (by omega)
termination_by n => n
decreasing_by unfold guardSize at *; omega

/-! ## `pfault` -/

/-- A function's placed code is runnable under any boundary whose innermost
call in returns to foreign code. -/
theorem placed_func_runnable {E : ECtx} (hP : Placed E) {u fi : Nat} {un : Mx.Unit} {f : Mx.Func}
    {ctl : List Open.Ctl} (hu : E.P[u]? = some un) (hf : un.funcs[fi]? = some f) (henv : EnvForeign E.I ctl) :
    ORunnable E.I ctl (E.pl.entry u fi) (sized (emitFunc (E.opts u) fi f (spillAll f))) := by
  intro m c hm hc
  rcases hP.kinds u un fi f hu hf m c hc with ⟨i, hdc⟩ | hz
  · obtain ⟨hat, hext, hfor⟩ := hP.plain u un fi f hu hf m c hc i hdc
    refine .inl ⟨i, hdc, hat, ?_⟩
    rintro (⟨g, sig, hg, ha⟩ | ⟨sv, ra, w, ctl', rfl, hra⟩)
    · exact hext g sig hg ha
    · exact hfor (hra ▸ henv sv ra w ctl' rfl)
  · exact .inr hz

/-- **The `pfault` field**: from a `PFault` state the prologue's probes
fault in the guard. -/
theorem emitSim_pfault {E : ECtx} (hP : Placed E) (hGB : GuardBig E) :
    ∀ s ctl h, OInv E.I (.run s ctl h) → PFault E s ctl → SimAtI E (.run s ctl h) .fault := by
  intro s ctl h hi hpf
  obtain ⟨u, un, fi, f, hu, hf, hpc, henv, hlo, htop, hlt⟩ := hpf
  refine .inr (evI_fault_of_oreach (n := (grow ((Frame.ofFunc f (spillAll f)).size - 8)).length) ?_)
  have hpl := hP.func u un fi f hu hf
  have hrun := placed_func_runnable hP hu hf henv
  have hcode : sized (emitFunc (E.opts u) fi f (spillAll f)) =
      ⟨.label (symLabel (E.opts u) f.name), 0⟩ ::
        (sized (grow ((Frame.ofFunc f (spillAll f)).size - 8)) ++
          sized ((sctxOf (E.opts u) fi f (spillAll f)).fr.saves.flatMap
              (fun (r, o) => stRsp ((sctxOf (E.opts u) fi f (spillAll f)).fr.rspOff o) r) ++
            (f.params.zip argRegs).flatMap (fun ((w, v), r) =>
              movReg .rax r :: zext w .rax ++ (sctxOf (E.opts u) fi f (spillAll f)).toFCtx.stV v .rax) ++
            jumpTo (blockLabel (E.opts u) fi f.entry) ++
            blocksCode (sctxOf (E.opts u) fi f (spillAll f)) 0 f.blocks ++
            trampsCode (sctxOf (E.opts u) fi f (spillAll f)) 0 f.blocks ++ [.label (endLabel (E.opts u) fi)])) := by
    rw [emitFunc_eq]
    simp only [prologue, sized, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl
  rw [hcode] at hpl hrun
  obtain ⟨hc0, hpl1⟩ := hpl.cons
  have hrun1 := hrun.cons.2
  have hpc1 : s.pc = E.I.base.exe.addrOf (E.pl.entry u fi + 1) := by
    rw [← addrOf_succ_eq hc0, hpc]; simp; rfl
  have h16 := size_ge16 f
  exact grow_fault hP.good hGB _ _ _ s hpl1 hrun1 hpc1 hi (by omega) (by omega) (by omega)

/-! ## The registers of a new activation of a call in -/

/-- The registers of an activation entered with argument registers `xs`:
each parameter its argument zero-extended from its width, every other
register `d`. -/
def entryRegs : List (Bits × Mx.VReg) → List (BitVec 64) → (Mx.VReg → BitVec 64) → Mx.Regs
  | (w, p) :: ps, x :: xs, d => fun v => if v = p then Val.zext w x else entryRegs ps xs d v
  | _, _, d => d

theorem entryRegs_other (d : Mx.VReg → BitVec 64) {v : Mx.VReg} :
    ∀ (ps : List (Bits × Mx.VReg)) (xs : List (BitVec 64)), (∀ p ∈ ps, p.2 ≠ v) → entryRegs ps xs d v = d v
  | [], _, _ => rfl
  | (_, _) :: _, [], _ => rfl
  | (w, p) :: ps, x :: xs, hv => by
    simp only [entryRegs]
    rw [if_neg (fun h => hv (w, p) (List.mem_cons_self ..) h.symm)]
    exact entryRegs_other d ps xs fun q hq => hv q (List.mem_cons_of_mem _ hq)

theorem entryRegs_param (d : Mx.VReg → BitVec 64) :
    ∀ (ps : List (Bits × Mx.VReg)) (xs : List (BitVec 64)), (ps.map (·.2)).Nodup →
      ∀ (j : Nat) (p : Bits × Mx.VReg) (x : BitVec 64), ps[j]? = some p → xs[j]? = some x →
        entryRegs ps xs d p.2 = Val.zext p.1 x
  | [], _, _, j, p, x, hp, _ => by simp at hp
  | _ :: _, [], _, j, p, x, _, hx => by simp at hx
  | (w, q) :: ps, y :: xs, hn, 0, p, x, hp, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hx
    subst hp hx; simp [entryRegs]
  | (w, q) :: ps, y :: xs, hn, j + 1, p, x, hp, hx => by
    simp only [List.getElem?_cons_succ] at hp hx
    rw [List.map_cons, List.nodup_cons] at hn
    have hne : p.2 ≠ q := fun h => hn.1 (h ▸ List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩)
    simp only [entryRegs, if_neg hne]
    exact entryRegs_param d ps xs hn.2 j p x hp hx

theorem argsIn_congr {ρ ρ' : Mx.Regs} :
    ∀ (ps : List (Bits × Mx.VReg)) (vs : List C.AbiVal), (∀ q ∈ ps, ρ' q.2 = ρ q.2) →
      Mx.ArgsIn ps vs ρ → Mx.ArgsIn ps vs ρ'
  | [], [], _, h => h
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | (w, r) :: ps, .mk n x :: vs, hq, ⟨hn, hx, h⟩ =>
    ⟨hn, by rw [hq (w, r) (List.mem_cons_self ..)]; exact hx,
      argsIn_congr ps vs (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) h⟩

/-- The arguments of the widths of the parameters, in the registers. -/
def entryArgs (ps : List (Bits × Mx.VReg)) (xs : List (BitVec 64)) : List C.AbiVal :=
  ((ps.map (·.1.n)).zip xs).map fun (w, x) => Open.abiOf w x

theorem argsIn_entry (d : Mx.VReg → BitVec 64) :
    ∀ (ps : List (Bits × Mx.VReg)) (xs : List (BitVec 64)), (ps.map (·.2)).Nodup → ps.length ≤ xs.length →
      Mx.ArgsIn ps (entryArgs ps xs) (entryRegs ps xs d)
  | [], xs, _, _ => by cases xs <;> trivial
  | _ :: _, [], _, hl => by simp at hl
  | (w, q) :: ps, y :: xs, hn, hl => by
    rw [List.map_cons, List.nodup_cons] at hn
    refine ⟨rfl, ?_, argsIn_congr ps _ (fun p hp => ?_) (argsIn_entry d ps xs hn.2 (by simp at hl; omega))⟩
    · show Mx.low w (entryRegs ((w, q) :: ps) (y :: xs) d q) = y.setWidth w.n
      simp only [entryRegs, ↓reduceIte, low_zext]; rfl
    · have hne : p.2 ≠ q := fun h => hn.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [entryRegs, if_neg hne]

theorem argsFit_entry : ∀ (ps : List (Bits × Mx.VReg)) (xs : List (BitVec 64)), ps.length ≤ xs.length →
    Mx.argsFit ps (entryArgs ps xs) = true
  | [], xs, _ => by cases xs <;> rfl
  | _ :: _, [], hl => by simp at hl
  | (w, q) :: ps, y :: xs, hl => by
    have := argsFit_entry ps xs (by simp at hl; omega)
    simpa [entryArgs, Mx.argsFit, Open.abiOf] using this

theorem argRegs_get (r : Reg64s) : ∀ (j : Nat) (R : Reg64), Backend.X64.argRegs[j]? = some R →
    (X64.argRegs r)[j]? = some (r.get64 R)
  | 0, R, h | 1, R, h | 2, R, h | 3, R, h | 4, R, h | 5, R, h => by
    simp [Backend.X64.argRegs] at h; subst h; rfl
  | j + 6, R, h => by simp [Backend.X64.argRegs] at h

end VerifiedCC.Proof.Emit
