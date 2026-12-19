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
* **`callIn`** (`emitSim_callIn`): the environment's memory is mirrored
  (`envMirror`; a contract violation is the source's `envBad`), then the
  source calls in at the same stack pointer (`rsp + 8`), the parameters
  holding the argument registers zero-extended (`entryRegs`) and every
  other register its home's bytes, matching at the function's label
  (`EntryAt`, with the environment's frame `Rest.env`), or, when the frame
  does not fit, faults (`callInFault`, matched by `PFault`). What it
  assumes of the link, the interface and `Mx.Ok` is `EntryIface`; it also
  takes `SlotsNodup`, `EnvAgree`, `WaitFrames` and `ShapeStep` (the
  memory after the environment's turn has the stack's shape).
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
      EvI E.EM E.tgt E.src (Match E) .fault (.run t ctl h)
  | _, _, .done hq => hq.elim
  | _, t, .step (n := n) h₁ h₂ h₃ => by
    refine EvI.mk (fun hf => by simp [ECtx.tgt, Open.lts] at hf) (fun _ => .inl ?_) (fun l t' hs => ?_)
    · obtain ⟨l, t', ht'⟩ := h₃; exact ⟨l, t', ht'⟩
    · obtain ⟨hl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨ECtx.quiet hl, .inl trivial⟩
      · exact .inr ⟨ECtx.quiet hl, .inr (evI_fault_of_oreach (h₂ l s' hs))⟩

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
theorem wp_subRspC {n : Nat} (hp : J.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → WpF J s.dmem F Q (next d)) :
    WpF J s.dmem F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- The stack probe `cmp byte [rsp], 0` (any resolver): flags only. -/
theorem wp_probeC {bs : List (BitVec 8)} (hp : J.canExec p)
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
  refine wp_subRspC hex0 fun d hd => ?_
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
    refine wp_probeC hex1 hbs fun st => ?_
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
    ORunnable E.I ctl (E.pl.entry u fi) (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f))) := by
  intro m c hm hc
  rcases hP.kinds u un fi f hu hf m c hc with ⟨i, hdc⟩ | hz
  · obtain ⟨hat, hours, hfor⟩ := hP.plain u un fi f hu hf m c hc i hdc
    refine .inl ⟨i, hdc, hat, hours, ?_⟩
    rintro ⟨sv, ra, ctl', rfl, hra⟩
    exact instr_ne_foreignRet hat hfor (henv sv ra ctl' rfl) hra
  · exact .inr hz

/-- **The `pfault` field**: from a `PFault` state the prologue's probes
fault in the guard. -/
theorem emitSim_pfault {E : ECtx} (hP : Placed E) (hGB : GuardBig E) :
    ∀ s ctl h, OInv E.I (.run s ctl h) → PFault E s ctl → SimAtI E (.run s ctl h) .fault := by
  intro s ctl h hi hpf
  obtain ⟨u, un, fi, f, hu, hf, hpc, henv, hlo, htop, hlt⟩ := hpf
  refine .inr (evI_fault_of_oreach (n := (grow ((Frame.ofFunc f (E.al f)).size - 8)).length) ?_)
  have hpl := hP.func u un fi f hu hf
  have hrun := placed_func_runnable hP hu hf henv
  have hcode : sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)) =
      sized (entryLabels (E.opts u) fi f) ++
        (sized (grow ((Frame.ofFunc f (E.al f)).size - 8)) ++
          sized ((sctxOf (E.opts u) (E.fns u) fi f (E.al f)).fr.saves.flatMap
              (fun (r, o) => stRsp ((sctxOf (E.opts u) (E.fns u) fi f (E.al f)).fr.rspOff o) r) ++
            (paramSrcs f.params f.pflt).flatMap (paramMove (sctxOf (E.opts u) (E.fns u) fi f (E.al f)).toFCtx) ++
            jumpTo (blockLabel (E.opts u) fi f.entry) ++
            blocksCode (sctxOf (E.opts u) (E.fns u) fi f (E.al f)) 0 f.blocks ++
            trampsCode (sctxOf (E.opts u) (E.fns u) fi f (E.al f)) 0 f.blocks ++ [.label (endLabel (E.opts u) fi)])) := by
    rw [emitFunc_eq]
    simp only [prologue, sized, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl
  rw [hcode] at hpl hrun
  obtain ⟨hpl0, hpl1⟩ := hpl.append
  have hrun1 := hrun.append.2
  have hpc1 : s.pc = E.I.base.exe.addrOf (E.pl.entry u fi + (sized (entryLabels (E.opts u) fi f)).length) := by
    rw [entryLabels_addr hpl0, hpc]; rfl
  have h16 := size_ge16 f (E.al f)
  exact grow_fault hP.good hGB _ _ _ s hpl1 hrun1 hpc1 hi.1 (by omega) (by omega) (by omega)

/-! ## The registers of a new activation of a call in -/

/-- The callee's other registers: what their homes hold, the registers
`ρr` or the spill slots of the frame at `sp`. -/
def homeRegs (fn : Mx.Func) (al : Assignment) (ρr : Reg64 → BitVec 64) (M : DataMem) (sp : Nat) : Mx.Regs :=
  fun v => match al.loc v with
  | .reg S => ρr S
  | .spill k => (load64 M (sp + (Frame.ofFunc fn al).spillOff k)).getD 0

theorem homeIn_of {c : FCtx} {ρ : Reg64 → BitVec 64} {M : DataMem} {sp : Nat} {v : Mx.VReg} {x : BitVec 64}
    (hr : ∀ S, c.a.loc v = .reg S → ρ S = x)
    (hs : ∀ k, c.a.loc v = .spill k → load64 M (sp + c.fr.spillOff k) = some x) : HomeIn c ρ M sp v x := by
  unfold HomeIn
  cases h : c.a.loc v with
  | reg S => exact hr S h
  | spill k => exact hs k h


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
  | (w, r) :: ps, .sse n x :: vs, hq, ⟨hn, hx, h⟩ =>
    ⟨hn, by rw [hq (w, r) (List.mem_cons_self ..)]; exact hx,
      argsIn_congr ps vs (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) h⟩

/-- The arguments of the widths and classes `fl` of the parameters, from
their registers' values `xs` (`entryVals`): each value's low bits. -/
def entryArgs : List (Bits × Mx.VReg) → List Bool → List (BitVec 64) → List C.AbiVal
  | p :: ps, b :: fl, x :: xs => Mx.abiOf b p.1 (x.setWidth p.1.n) :: entryArgs ps fl xs
  | _, _, _ => []

theorem argsIn_entry (d : Mx.VReg → BitVec 64) :
    ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (xs : List (BitVec 64)), (ps.map (·.2)).Nodup →
      fl.length = ps.length → ps.length ≤ xs.length →
      Mx.ArgsIn ps (entryArgs ps fl xs) (entryRegs ps xs d)
  | [], fl, xs, _, _, _ => by cases fl <;> cases xs <;> trivial
  | _ :: _, [], _, _, hl1, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, _, hl => by simp at hl
  | (w, q) :: ps, b :: fl, y :: xs, hn, hl1, hl => by
    rw [List.map_cons, List.nodup_cons] at hn
    have ih := argsIn_entry d ps fl xs hn.2 (by simpa using hl1) (by simp at hl; omega)
    have hc : ∀ p ∈ ps, entryRegs ((w, q) :: ps) (y :: xs) d p.2 = entryRegs ps xs d p.2 := fun p hp => by
      have hne : p.2 ≠ q := fun h => hn.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [entryRegs, if_neg hne]
    have hq : Mx.low w (entryRegs ((w, q) :: ps) (y :: xs) d q) = y.setWidth w.n := by
      simp only [entryRegs, ↓reduceIte, low_zext]; rfl
    cases b
    · exact ⟨rfl, hq, argsIn_congr ps _ hc ih⟩
    · exact ⟨rfl, hq, argsIn_congr ps _ hc ih⟩

/-- The arguments `entryArgs` fit the parameters, of their classes `fl`. -/
theorem argsFit_entry : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (xs : List (BitVec 64)),
    fl.length = ps.length → ps.length ≤ xs.length →
    Mx.argsFit ps fl (entryArgs ps fl xs) = true
  | [], [], xs, _, _ => by cases xs <;> rfl
  | [], _ :: _, _, hl1, _ => by simp at hl1
  | _ :: _, [], _, hl1, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, hl => by simp at hl
  | (w, q) :: ps, b :: fl, y :: xs, hl1, hl => by
    have := argsFit_entry ps fl xs (by simpa using hl1) (by simp at hl; omega)
    cases b <;> simpa [entryArgs, Mx.argsFit, Mx.abiOf] using this

theorem entryArgs_get : ∀ {ps : List (Bits × Mx.VReg)} {fl : List Bool} {xs : List (BitVec 64)} {i : Nat}
    {v : C.AbiVal}, (entryArgs ps fl xs)[i]? = some v →
      ∃ p b x, ps[i]? = some p ∧ fl[i]? = some b ∧ xs[i]? = some x ∧ v = Mx.abiOf b p.1 (x.setWidth p.1.n)
  | [], _, _, _, _, h => by simp [entryArgs] at h
  | _ :: _, [], _, _, _, h => by simp [entryArgs] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [entryArgs] at h
  | p :: ps, b :: fl, x :: xs, 0, v, h => by
    simp only [entryArgs, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨p, b, x, rfl, rfl, rfl, h.symm⟩
  | _ :: ps, _ :: fl, _ :: xs, i + 1, v, h => by
    simp only [entryArgs, List.getElem?_cons_succ] at h
    exact entryArgs_get (ps := ps) (fl := fl) (xs := xs) h

/-- The classes of `entryArgs` are the parameters'. -/
theorem clsOf_entryArgs : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (xs : List (BitVec 64)),
    fl.length = ps.length → ps.length ≤ xs.length → AbiClassify.clsOf (entryArgs ps fl xs) = fl
  | [], [], _, _, _ => by cases ‹List (BitVec 64)› <;> rfl
  | [], _ :: _, _, hl1, _ => by simp at hl1
  | _ :: _, [], _, hl1, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, hl => by simp at hl
  | (w, q) :: ps, b :: fl, y :: xs, hl1, hl => by
    have := clsOf_entryArgs ps fl xs (by simpa using hl1) (by simp at hl; omega)
    simp only [AbiClassify.clsOf, entryArgs, List.map_cons] at this ⊢
    rw [this]; cases b <;> rfl

/-- The values of a call in's arguments, by position: each parameter's
register (`argSrcs`) read in `d` (`srcVal`; `0` for one with none). -/
def entryVals (fl : List Bool) (d : MachineData) : List (BitVec 64) :=
  (argSrcs fl).map fun o => (o.map (srcVal d)).getD 0

theorem entryVals_length (fl : List Bool) (d : MachineData) : (entryVals fl d).length = fl.length := by
  simp [entryVals, argSrcs_length]

theorem entryVals_get {fl : List Bool} {d : MachineData} {j : Nat} {q : ArgSrc}
    (h : (argSrcs fl)[j]? = some (some q)) : (entryVals fl d)[j]? = some (srcVal d q) := by
  simp [entryVals, h]

theorem argRegs_get (r : Reg64s) : ∀ (j : Nat) (R : Reg64), Backend.X64.argRegs[j]? = some R →
    (X64.argRegs r)[j]? = some (r.get64 R)
  | 0, R, h | 1, R, h | 2, R, h | 3, R, h | 4, R, h | 5, R, h => by
    simp [Backend.X64.argRegs] at h; subst h; rfl
  | j + 6, R, h => by simp [Backend.X64.argRegs] at h

/-! ## `callIn` -/

theorem argRegs_argGpr (d : MachineData) : ∀ (i : Nat) (x : BitVec 64), (X64.argRegs d.regs)[i]? = some x →
    AbiClassify.argGpr d i = x.toNat
  | 0, x, h | 1, x, h | 2, x, h | 3, x, h | 4, x, h | 5, x, h => by
    simp [X64.argRegs] at h; subst h; rfl
  | i + 6, x, h => by simp [X64.argRegs] at h

/-- **A call in's arguments where the psABI puts them** (`ArgsInAt`):
the low bits of each parameter's register (`argSrcs`, by class: the
INTEGER and SSE argument registers in order), at the parameters' widths.
The classes fit the banks (`regsFit`), and an SSE parameter is 32 or 64
bits (`hw`). -/
theorem argsInAt_entry (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat)
    (hfit : regsFit fl = true) (hfl : fl.length = ps.length)
    (hw : ∀ (j : Nat) (p : Bits × Mx.VReg), ps[j]? = some p → fl[j]? = some true → p.1.n = 32 ∨ p.1.n = 64) :
    Abi.ArgsInAt (entryArgs ps fl (entryVals fl d)) d top := by
  have hlen : ps.length ≤ (entryVals fl d).length := by rw [entryVals_length]; omega
  have hcls := clsOf_entryArgs ps fl (entryVals fl d) hfl hlen
  have hfit' := hfit
  simp only [regsFit, Bool.and_eq_true, decide_eq_true_eq] at hfit'
  obtain ⟨hg, hk⟩ := hfit'
  refine AbiClassify.argsInAt_of_scalars (fun v hv => ?_) (by rw [hcls]; simpa [Backend.X64.argRegs] using hg)
    (by rw [hcls]; simpa [maxSse, xmmRegs] using hk) (fun i w x hv => ?_) (fun i w x hv => ?_)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨p, b, y, hp, hb, -, he⟩ := entryArgs_get (List.getElem?_eq_getElem hi)
    rw [he]
    cases b
    · exact .inl (bits_n_abi p.1)
    · exact .inr (hw i p hp hb)
  · obtain ⟨p, b, y, -, hb, hy, he⟩ := entryArgs_get hv
    cases b
    · simp only [Mx.abiOf, Bool.false_eq_true, ↓reduceIte, C.AbiVal.mk.injEq] at he
      obtain ⟨rfl, hx⟩ := he
      rw [eq_of_heq hx, hcls, BitVec.toNat_setWidth]
      have hlt := AbiClassify.count_take_lt hb
      obtain ⟨R, hR⟩ : ∃ R, Backend.X64.argRegs[(fl.take i).count false]? = some R :=
        ⟨_, List.getElem?_eq_getElem (by simp only [Backend.X64.argRegs, List.length_cons, List.length_nil] at hg ⊢; omega)⟩
      have hs : (argSrcs fl)[i]? = some (some (.gpr R)) := by rw [argSrcs_getElem?, hb]; simp [hR]
      rw [entryVals_get hs] at hy
      cases hy
      rw [argRegs_argGpr d _ _ (argRegs_get _ _ R hR)]; rfl
    · simp [Mx.abiOf] at he
  · obtain ⟨p, b, y, -, hb, hy, he⟩ := entryArgs_get hv
    cases b
    · simp [Mx.abiOf] at he
    · simp only [Mx.abiOf, ↓reduceIte, C.AbiVal.sse.injEq] at he
      obtain ⟨rfl, hx⟩ := he
      rw [eq_of_heq hx, hcls]
      have hlt := AbiClassify.count_take_lt hb
      obtain ⟨r, hr⟩ : ∃ r, xmmRegs[(fl.take i).count true]? = some r :=
        ⟨_, List.getElem?_eq_getElem (by simp only [maxSse, xmmRegs, List.length_cons, List.length_nil] at hk ⊢; omega)⟩
      have hs : (argSrcs fl)[i]? = some (some (.xmm r)) := by rw [argSrcs_getElem?, hb]; simp [hr]
      rw [entryVals_get hs] at hy
      cases hy
      exact xmmVal_xlo_at d hr _ (by cases p.1 <;> simp [Bits.n])

/-- An SSE parameter is 32 or 64 bits, from the signature's widths
(`Mx.Ok`). -/
theorem sse_param_width {fn : Mx.Func} (h : fn.params.map (·.1) = fn.sig.params.map Mx.width) :
    ∀ (j : Nat) (p : Bits × Mx.VReg), fn.params[j]? = some p → fn.pflt[j]? = some true → p.1.n = 32 ∨ p.1.n = 64 := by
  intro j p hp hb
  have h1 := congrArg (·[j]?) h
  simp only [List.getElem?_map, hp, Option.map_some] at h1
  simp only [Mx.Func.pflt, List.getElem?_map] at hb
  cases ht : fn.sig.params[j]? with
  | none => rw [ht] at h1; cases h1
  | some t =>
    rw [ht] at h1 hb
    simp only [Option.map_some, Option.some.injEq] at h1 hb
    rw [h1]; exact flt_width hb

/-- **What the `callIn` obligation assumes of the link and the units**
(hypotheses: the link's placement of the functions, `Mx.Ok`'s facts and
the emitter's check of the parameters). -/
structure EntryIface (E : ECtx) : Prop where
  /-- A function of the units the flat layout finds at an address
  (`Mx.findByAddr`) is placed there. -/
  entry : ∀ (pc : Int64) (u : Nat) (fn : Mx.Func), Mx.findByAddr E.P E.FL pc.toBitVec.toNat = some (u, fn) →
    ∃ un, E.P[u]? = some un ∧ fn ∈ un.funcs ∧ pc = E.addr (E.pl.entry u (un.funcs.idxOf fn))
  /-- The flat layout's frame of a function is emission's (`Emit.layout`). -/
  frame : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
    E.FL.frame (Cfg.symOfRef u fn.name) = some (frameOf fn (E.al fn))
  /-- A function's entry block exists (`Mx.Ok`). -/
  entryBlock : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs → ∃ b, fn.block fn.entry = some b
  /-- A function's parameters are distinct registers (`Mx.Ok`). -/
  paramsNodup : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs → (fn.params.map (·.2)).Nodup
  /-- A function's parameters fit the argument registers, at most six
  INTEGER and eight SSE ones (the emitter's check, `regsFit_of`). -/
  regsFit : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
    regsFit fn.pflt = true
  /-- A function's parameters have the widths of its signature (`Mx.Ok`). -/
  sig : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
    fn.params.map (·.1) = fn.sig.params.map Mx.width
  /-- A function has a class for each parameter (`Mx.Ok`). -/
  pfltLen : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
    fn.pflt.length = fn.params.length

theorem pend_not_internal {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) : ∀ c ret is t stk', stk ≠ .internal c ret is t :: stk' := by
  cases h <;> intro _ _ _ _ _ h' <;> cases h'

theorem pend_envTop {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) : Mx.envTop stk (Open.bound E.I ctl) = Open.bound E.I ctl := by
  cases h with
  | nil => rfl
  | pending hok _ _ hsp =>
    show Bridge.Flat.frameBase _ = _
    rw [bound_ext, hsp]; exact sp_aligned hok

/-- **A call in's stack top meets the source's share of the stack**: a
top at or below the open process's bound (`Open.Step.callIn`) meets
`ECtx.O.top` at the wait state of the same bound, whatever the live
allocations (the `top` part of `Mx.EnvSP`; its alignment and room above
the guard are separate). -/
theorem pend_callTop {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (hp : Bridge.Flat.Heap) {r : Nat} (hr : r ≤ Open.bound E.I ctl) :
    E.O.top stk (Open.bound E.I ctl) hp r := by
  simp only [ECtx.O, Mx.EnvStack.below_top]; rw [pend_envTop h]; exact hr

theorem pend_bound_le {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) : Open.bound E.I ctl ≤ E.I.base.top := by
  cases h with
  | nil => exact Nat.le_refl _
  | pending hok _ _ hsp =>
    rw [bound_ext, hsp]
    have := sp_le_ra hok; have := hok.frameIn.2.2.1; have := hok.size8; omega

theorem getElem?_idxOf {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    l[l.idxOf a]? = some a := by
  have hlt := List.idxOf_lt_length_of_mem h
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- **The `callIn` field**: the environment's memory mirrored
(`envMirror`), then the source's call in to the function's label
(`EntryAt`), or its fault when the frame does not fit (`PFault`), with
the arguments the low bits of the argument registers (`entryArgs`,
`ArgsInAt`). A call in to an address where the units define no function
is the source's `envBad`, with no arguments: `C.CallInShape` admits any
there (docs/design/ABI-MATCH.md, section 3). -/
theorem emitSim_callIn {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E)
    (hSh : ShapeStep E.I) (hEI : EntryIface E) :
    ∀ s ctl h stk m sp hp f d top ops t',
      OInv E.I (.wait s ctl h) → Match E (.wait s ctl h) (.wait stk m sp hp) →
      E.tgt.step (.wait s ctl h) (some (.callIn f d top ops)) t' →
      ∃ b s', LblBy E.EM (some (.callIn f d top ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s' := by
  intro s ctl h stk m sp hp f d' top ops t' hi hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  have hi' := hSh _ _ _ hi hst
  obtain ⟨hpend, hMA, hsp, rfl⟩ := hm
  have hwin := envBound_window hpend
  subst hsp
  cases hst with
  | @callIn _ _ _ pc _ M' h' _ ra hours henv h16 hlo hbnd hfr hra hdm hdf =>
  have hmir := envMirror_below hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hwin.2 hwin.1 hMA henv
  cases hfind : Mx.findByAddr E.P E.FL pc.toBitVec.toNat with
  | none =>
    have hlbl : LblBy E.EM (some (.callIn pc.toBitVec.toNat d' (Open.bound E.I ctl) ops))
        [.callIn pc.toBitVec.toNat [] ops] :=
      Abi.EvMatch.one ⟨rfl, rfl, AbiClassify.argsInAt_of_regs (by simp) (by simp) (by simp)⟩
    obtain ⟨-, hgood | hbad⟩ := hmir
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
        (Mx.Step.envBad (ev := .callIn _ [] ops) ⟨.inl hfind, .inr (.inl ⟨m', hresp, hfind⟩)⟩), trivial⟩
    · exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
        (Mx.Step.envBad (ev := .callIn _ [] ops) ⟨.inl hfind, .inl hbad⟩), trivial⟩
  | some p =>
  obtain ⟨u, fn⟩ := p
  obtain ⟨un, hu, hfm, hpcE⟩ := hEI.entry pc u fn hfind
  have hpl := hEI.pfltLen u un fn hu hfm
  have hlen' : fn.params.length ≤ (entryVals fn.pflt d').length := by rw [entryVals_length]; omega
  have hfit := argsFit_entry fn.params fn.pflt _ hpl hlen'
  have hlbl : LblBy E.EM (some (.callIn pc.toBitVec.toNat d' (Open.bound E.I ctl) ops))
      [.callIn pc.toBitVec.toNat (entryArgs fn.params fn.pflt (entryVals fn.pflt d')) ops] :=
    Abi.EvMatch.one ⟨rfl, rfl, argsInAt_entry fn.params fn.pflt d' _ (hEI.regsFit u un fn hu hfm) hpl
      (sse_param_width (hEI.sig u un fn hu hfm))⟩
  obtain ⟨hheap, hgood | hbad⟩ := hmir
  case inr =>
    exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
      (Mx.Step.envBad (ev := .callIn _ _ ops) ⟨.inr ⟨u, fn, hfind, Mx.argsShape_of_argsFit hfit⟩, .inl hbad⟩),
      trivial⟩
  have hfrm := hEI.frame u un fn hu hfm
  have hsh' : MemShape E.I M' := by rw [← hdm]; exact hi'.1
  have hbt := pend_bound_le hpend
  have hstk := hEA.stackLo
  -- the stack pointer
  generalize hr : d'.regs.rsp.toNat = r at h16 hlo hbnd hra
  have htop2 : r + 8 < 2 ^ 64 := by
    have htl := hP.topLe
    rcases Nat.lt_or_ge (r + 8) (2 ^ 64) with h1 | h1
    · exact h1
    · have : (byte M' (2 ^ 64 - 1)).isSome := hsh'.2.1 _ (by omega) (by omega)
      rw [hsh'.2.2] at this; cases this
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  have henvsp : Mx.EnvSP E.FL E.O stk (Open.bound E.I ctl) (Bridge.Flat.heapAfter hp ops) (r + 8) :=
    ⟨by omega, by omega, pend_callTop hpend _ hbnd⟩
  have hsz : (frameOf fn (E.al fn)).size = (Frame.ofFunc fn (E.al fn)).size := rfl
  have h16f := size_ge16 fn (E.al fn)
  by_cases hfits : E.FL.stackLo + (frameOf fn (E.al fn)).size ≤ r + 8
  case neg =>
    refine ⟨_, .fault, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.callInFault hresp hfind hfit hfrm henvsp
      (by omega)), ?_⟩
    refine ⟨u, un, un.funcs.idxOf fn, fn, hu, getElem?_idxOf hfm, hpcE, fun sv ra' ctl' hc => ?_,
      ?_, ?_, ?_⟩
    · cases hc; exact hfr
    · show E.I.base.stackLo ≤ d'.regs.rsp.toNat; omega
    · show d'.regs.rsp.toNat + 8 ≤ _; omega
    · show d'.regs.rsp.toNat + 8 < _; rw [← hsz]; omega
  obtain ⟨b, hb⟩ := hEI.entryBlock u un fn hu hfm
  let fr := frameOf fn (E.al fn)
  let dflt : Mx.VReg → BitVec 64 := homeRegs fn (E.al fn) d'.regs.get64 M' (r + 8 - fr.size)
  let ρ := entryRegs fn.params (entryVals fn.pflt d') dflt
  let a : Mx.Act := Mx.enter u fn fr (r + 8) (Open.bound E.I ctl) ρ (Bridge.Flat.heapAfter hp ops)
  refine ⟨_, .run a b.body b.term stk m', hlbl, plus_one (L := E.src) (l := some _)
    (Mx.Step.callIn hresp hfind hfit hfrm henvsp hfits hb
      (argsIn_entry dflt fn.params fn.pflt _ (hEI.paramsNodup u un fn hu hfm) hpl hlen')), ?_⟩
  have hok : FrameOK E a := ⟨⟨un, hu, hfm⟩, rfl, by show (r + 8) % 16 = 0; omega,
    by show E.I.base.stackLo ≤ r + 8 - (frameOf fn (E.al fn)).size; omega,
    by show (frameOf fn (E.al fn)).size ≤ r + 8; omega,
    by show r + 8 ≤ _; omega, hP.topLe⟩
  have hasp : a.sp = r + 8 - fr.size := rfl
  refine ⟨hheap.symm, hdf, hMA'.mono fun x hx => ?_, fn.entry, b, 0, hb, rfl, rfl, Nat.zero_le _, .inr (.inl ?_)⟩
  · simp only [Bool.or_eq_false_iff] at hx
    rw [hdm]; exact hMA' x hx.2
  have hfidx : fidx E a = un.funcs.idxOf fn := by simp [fidx, a, Mx.enter, hu]
  refine ⟨rfl, rfl, by show pc = _; rw [hpcE, hfidx]; rfl, by show d'.regs.rsp.toNat + 8 = r + 8; omega,
    fun q hq => ?_, fun v hv hnp => ?_, ?_⟩
  · obtain ⟨j, hpj, hsj⟩ := mem_paramSrcs.mp hq
    exact entryRegs_param dflt fn.params _ (hEI.paramsNodup u un fn hu hfm) j q.1 _ hpj (entryVals_get hsj)
  · have hρv : entryRegs fn.params (entryVals fn.pflt d') dflt v = dflt v := entryRegs_other dflt fn.params _ hnp
    refine homeIn_of (fun S hS => ?_) (fun k hk => ?_)
    · have hS' : (E.al fn).loc v = .reg S := hS
      show _ = entryRegs fn.params (entryVals fn.pflt d') dflt v
      rw [hρv]; simp only [dflt, homeRegs, hS']
    · have hk' : (E.al a.fn).loc v = .spill k := hk
      show load64 d'.dmem (a.sp + (fctx E a).fr.spillOff k) = some (entryRegs fn.params (entryVals fn.pflt d') dflt v)
      rw [hρv, hdm]
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
        (readBytes_isSome (m := byte M') (a := a.sp + (fctx E a).fr.spillOff k) (n := 8) fun i hi8 => by
          have hres := spill_reserved hok hok.frameIn hv hk' (x := a.sp + (fctx E a).fr.spillOff k + i)
            (by omega) (by omega)
          simp only [Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq] at hres
          exact hsh'.2.1 _ (by have := hok.frameIn.1; omega) (by have := hok.frameIn.2.2.1; omega))
      have hd : dflt v = ofBytes bs := by
        have hk'' : (E.al fn).loc v = .spill k := hk
        have : dflt v = (load64 M' (a.sp + (fctx E a).fr.spillOff k)).getD 0 := by
          simp only [dflt, homeRegs, hk'']; rfl
        rw [this, load64_cat8, hbs]; rfl
      rw [load64_cat8, hbs, hd]; rfl
  · refine .env hok ?_ (pend_not_internal hpend) ?_ ?_ rfl hfr hbnd ?_
    · show load64 d'.dmem (r + 8 - 8) = some ra
      rw [Nat.add_sub_cancel, hdm]; exact hra
    · intro R hR
      simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · show (d'.regs.rsp + 8).toNat = r + 8
      rw [UInt64.toNat_add, hr]; exact Nat.mod_eq_of_lt (by simpa using htop2)
    · rw [hdm]; exact Pend.congrRW hP.valid hN hpend fun y hy hy2 => hkeep y hy hy2


end VerifiedCC.Proof.Emit
