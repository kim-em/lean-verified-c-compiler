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
  (`envMirror`; a contract violation is the source's `envBad`). The
  event's arguments are `inArgs`: the argument registers, then each
  stack slot's value bytes (`[rsp + 8 + 8 j]`) where readable, else
  `unread`. An `unread` argument fits no parameter list
  (`argsFit_unread`), so the source takes `envWrong` (`Mx.EnvWrong`),
  whether or not the frame fits. Otherwise the source calls in at the
  same stack pointer (`rsp + 8`), the parameters holding the argument
  registers zero-extended and the stack values (`entryRegs` of `inXs`)
  and every other register its home's bytes, matching at the function's
  label (`EntryAt`, with the environment's frame `Rest.env`), or, when
  the frame does not fit, faults (`callInFault`, matched by `PFault`). What it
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
            (stackParams f.params f.pflt).zipIdx.flatMap (fun ((w, v), j) =>
              stackParamMove (sctxOf (E.opts u) (E.fns u) fi f (E.al f)).toFCtx w v
                ((sctxOf (E.opts u) (E.fns u) fi f (E.al f)).fr.size + 8 * j)) ++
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
their registers' values `xs` (`inXs`): each value's low bits. -/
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

/-! ## A call in's stack arguments -/

/-- A call in's stack argument `j` of width `w` (psABI §3.2.3: at the
callee's `rsp + 8 + 8 j`), if readable (`Abi.Readable`): its value
bytes end by `top` and are mapped; their value. -/
def stackIn (d : MachineData) (top : Nat) (w : Bits) (j : Nat) : Option (BitVec 64) :=
  if d.regs.rsp.toNat + 8 + 8 * j + w.bytes ≤ top then
    (Abi.memBytes d.dmem (d.regs.rsp.toNat + 8 + 8 * j) w.bytes).map Mx.ofBytes
  else none

/-- A call in's argument `i` of width `w`, of the classes `fl`: its
register (`argSrcs`) read in `d` (`srcVal`), or for an INTEGER one past
the sixth, with `g` INTEGER ones before it, stack argument `g - 6` if
readable. Meant for classes that fit (`regsFit`, at most eight SSE):
every SSE argument then has a register (`inVal_sse`), and the stack
fallback is reached by INTEGER ones only; past an eighth SSE one it
would read a stack word, a case the call-in proof excludes. -/
def inVal (fl : List Bool) (d : MachineData) (top : Nat) (i : Nat) (w : Bits) : Option (BitVec 64) :=
  match (argSrcs fl)[i]? with
  | some (some q) => some (srcVal d q)
  | _ => stackIn d top w ((fl.take i).count false - 6)

/-- The arguments of a call in to parameters `ps` of classes `fl`: each
the low bits of its slot at the parameter's width, of its class, or
`unread` where the slot is not readable (`inVal`; for classes that fit,
`regsFit`). -/
def inArgs (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat) : List C.AbiVal :=
  (ps.zip fl).zipIdx.map fun ((p, b), i) => match inVal fl d top i p.1 with
    | some x => Mx.abiOf b p.1 (x.setWidth p.1.n)
    | none => .unread b p.1.n

/-- The 64-bit values of a call in to parameters `ps` (`inVal`), with
zero as a placeholder for an unreadable slot, which the call does not
pass: there the event has `unread` (`inArgs`) and the simulation takes
`envWrong` before any entry is built. Only when every slot is readable
are these the entry's values (`inArgs_eq`). -/
def inXs (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat) : List (BitVec 64) :=
  ps.zipIdx.map fun (p, i) => (inVal fl d top i p.1).getD 0

theorem inArgs_getElem? (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top i : Nat) :
    (inArgs ps fl d top)[i]? = ps[i]?.bind fun p => fl[i]?.map fun b => match inVal fl d top i p.1 with
      | some x => Mx.abiOf b p.1 (x.setWidth p.1.n)
      | none => .unread b p.1.n := by
  simp only [inArgs, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, List.zip_eq_zipWith,
    List.getElem?_zipWith]
  cases ps[i]? <;> cases fl[i]? <;> simp

theorem inArgs_get {ps : List (Bits × Mx.VReg)} {fl : List Bool} {d : MachineData} {top i : Nat} {v : C.AbiVal}
    (h : (inArgs ps fl d top)[i]? = some v) :
    ∃ p b, ps[i]? = some p ∧ fl[i]? = some b ∧
      ((∃ x, inVal fl d top i p.1 = some x ∧ v = Mx.abiOf b p.1 (x.setWidth p.1.n)) ∨
        (inVal fl d top i p.1 = none ∧ v = .unread b p.1.n)) := by
  rw [inArgs_getElem?] at h
  cases hp : ps[i]? with
  | none => simp [hp] at h
  | some p =>
    cases hb : fl[i]? with
    | none => simp [hp, hb] at h
    | some b =>
      simp only [hp, hb, Option.bind_some, Option.map_some, Option.some.injEq] at h
      refine ⟨p, b, rfl, rfl, ?_⟩
      cases hx : inVal fl d top i p.1 with
      | none => simp only [hx] at h; exact .inr ⟨rfl, h.symm⟩
      | some x => simp only [hx] at h; exact .inl ⟨x, rfl, h.symm⟩

theorem inXs_get (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top i : Nat) :
    (inXs ps fl d top)[i]? = ps[i]?.map fun p => (inVal fl d top i p.1).getD 0 := by
  simp only [inXs, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases ps[i]? <;> simp

theorem inXs_length (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat) :
    (inXs ps fl d top).length = ps.length := by simp [inXs]

/-- A parameter with a register (`argSrcs`) has its value. -/
theorem inVal_src {fl : List Bool} {d : MachineData} {top i : Nat} {w : Bits} {q : ArgSrc}
    (h : (argSrcs fl)[i]? = some (some q)) : inVal fl d top i w = some (srcVal d q) := by
  simp [inVal, h]

/-- An INTEGER parameter past the sixth, with `6 + k` INTEGER ones
before it, is stack argument `k`. -/
theorem inVal_stack {fl : List Bool} {d : MachineData} {top i k : Nat} {w : Bits} (hb : fl[i]? = some false)
    (hc : (fl.take i).count false = Backend.X64.argRegs.length + k) : inVal fl d top i w = stackIn d top w k := by
  simp only [inVal, argSrcs_of_stack hb hc, hc]
  congr 1; simp [Backend.X64.argRegs]

/-- Where the classes fit the banks, an SSE parameter is passed (in its
register). -/
theorem inVal_sse {fl : List Bool} (hfit : regsFit fl = true) {d : MachineData} {top i : Nat} {w : Bits}
    (hb : fl[i]? = some true) : (inVal fl d top i w).isSome := by
  rcases argSrcs_split hfit hb with ⟨q, hq⟩ | ⟨h, -⟩
  · rw [inVal_src hq]; rfl
  · cases h

theorem entryArgs_get? : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (xs : List (BitVec 64)) (i : Nat),
    (entryArgs ps fl xs)[i]? =
      ps[i]?.bind fun p => fl[i]?.bind fun b => xs[i]?.map fun x => Mx.abiOf b p.1 (x.setWidth p.1.n)
  | [], _, _, _ => by simp [entryArgs]
  | _ :: _, [], _, i => by cases i <;> simp [entryArgs]
  | _ :: _, _ :: _, [], i => by cases i <;> simp [entryArgs]
  | _ :: _, _ :: _, _ :: _, 0 => by simp [entryArgs]
  | _ :: ps, _ :: fl, _ :: xs, i + 1 => by
    simp only [entryArgs, List.getElem?_cons_succ]; exact entryArgs_get? ps fl xs i

/-- Where every slot is readable, a call in's arguments are those of the
values `inXs` (`entryArgs`). -/
theorem inArgs_eq {ps : List (Bits × Mx.VReg)} {fl : List Bool} {d : MachineData} {top : Nat}
    (hall : ∀ i p, ps[i]? = some p → (inVal fl d top i p.1).isSome) :
    inArgs ps fl d top = entryArgs ps fl (inXs ps fl d top) := by
  apply List.ext_getElem?
  intro i
  rw [entryArgs_get?, inXs_get, inArgs_getElem?]
  cases hp : ps[i]? with
  | none => rfl
  | some p =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hall i p hp)
    cases fl[i]? <;> simp [hx]

/-- Arguments that fit the parameters are all passed. -/
theorem argsFit_unread : ∀ {ps : List (Bits × Mx.VReg)} {fl : List Bool} {vs : List C.AbiVal},
    Mx.argsFit ps fl vs = true → ∀ v ∈ vs, v.isUnread = false
  | [], [], [], _ => by simp
  | (w, _) :: ps, f :: fl, v :: vs, h => by
    have ht : Mx.argsFit ps fl vs = true ∧ v.isUnread = false := by
      cases f <;> cases v <;> simp_all [Mx.argsFit, C.AbiVal.isUnread]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ht.2
    · exact argsFit_unread ht.1 x hx
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [Mx.argsFit] at h

/-- A call in's arguments have the parameters' shapes, passed or not. -/
theorem argsShape_inArgs (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat)
    (hl : fl.length = ps.length) : Mx.ArgsShape ps fl (inArgs ps fl d top) := by
  unfold Mx.ArgsShape
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_zipWith, List.getElem?_map, inArgs_getElem?]
  cases ps[i]? <;> cases fl[i]? <;> simp only [Option.map_none, Option.bind_none, Option.map_some,
    Option.bind_some, Option.some.injEq]
  rename_i p b
  cases inVal fl d top i p.1 <;> cases b <;> rfl

/-- The classes of a call in's arguments are the parameters', where the
classes fit the banks. -/
theorem clsOf_inArgs (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat)
    (hfit : regsFit fl = true) (hl : fl.length = ps.length) : AbiClassify.clsOf (inArgs ps fl d top) = fl := by
  apply List.ext_getElem?
  intro i
  simp only [AbiClassify.clsOf, List.getElem?_map, inArgs_getElem?]
  cases hp : ps[i]? with
  | none =>
    have : fl.length ≤ i := by rw [hl]; exact List.getElem?_eq_none_iff.mp hp
    simp [List.getElem?_eq_none this]
  | some p =>
    cases hb : fl[i]? with
    | none => rfl
    | some b =>
      simp only [Option.bind_some, Option.map_some]
      cases b with
      | true =>
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (inVal_sse (d := d) (top := top) (w := p.1) hfit hb)
        simp [hx, Mx.abiOf, AbiClassify.isSse]
      | false => cases inVal fl d top i p.1 <;> simp [Mx.abiOf, AbiClassify.isSse]

theorem leBytes_natOfBytes : ∀ bs : List (BitVec 8), Abi.leBytes (C.natOfBytes bs) bs.length = bs
  | [] => rfl
  | b :: bs => by
    have e : ∀ (x n : Nat), Abi.leBytes x (n + 1) = BitVec.ofNat 8 x :: Abi.leBytes (x / 256) n := by
      intro x n
      simp only [Abi.leBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one,
        List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hb := b.isLt
    rw [List.length_cons, e, C.natOfBytes,
      show (b.toNat + 256 * C.natOfBytes bs) / 256 = C.natOfBytes bs by omega, leBytes_natOfBytes bs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

theorem bits_n_eq (w : Bits) : w.n = 8 * w.bytes := by cases w <;> rfl

theorem ofBytes_toNat {bs : List (BitVec 8)} {w : Bits} (hl : bs.length = w.bytes) :
    (Mx.ofBytes bs).toNat = C.natOfBytes bs := by
  have hlt := natOfBytes_lt bs
  have h8 := bytes_le8 w
  have hle : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Mx.ofBytes, Bridge.Flat.ofBytes, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The bytes of a stack argument read at its width are its value's. -/
theorem valBytes_ofBytes {bs : List (BitVec 8)} {w : Bits} (hl : bs.length = w.bytes) :
    Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)) = bs := by
  have hlt := natOfBytes_lt bs
  simp only [Abi.valBytes, BitVec.toNat_setWidth, ofBytes_toNat hl]
  rw [bits_n_eq, hl.symm.trans (by rfl), show 8 * bs.length / 8 = bs.length by omega,
    Nat.mod_eq_of_lt hlt, leBytes_natOfBytes]

theorem zext_ofBytes {bs : List (BitVec 8)} {w : Bits} (hl : bs.length = w.bytes) :
    Val.zext w (Mx.ofBytes bs) = Mx.ofBytes bs := by
  have hlt := natOfBytes_lt bs
  apply BitVec.eq_of_toNat_eq
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    ofBytes_toNat hl]
  rw [bits_n_eq, ← hl, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by
    have h8 := bytes_le8 w
    have : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega)]

/-- **A call in's arguments where the psABI puts them** (`ArgsInAt`):
the low bits of each parameter's register (`argSrcs`, by class: the
INTEGER and SSE argument registers in order), at the parameters' widths,
and for each INTEGER parameter past the sixth its stack slot's value
bytes where readable, `unread` where not. The classes fit the banks
(`regsFit`), and an SSE parameter is 32 or 64 bits (`hw`). -/
theorem argsInAt_inArgs (ps : List (Bits × Mx.VReg)) (fl : List Bool) (d : MachineData) (top : Nat)
    (hfit : regsFit fl = true) (hfl : fl.length = ps.length)
    (hw : ∀ (j : Nat) (p : Bits × Mx.VReg), ps[j]? = some p → fl[j]? = some true → p.1.n = 32 ∨ p.1.n = 64) :
    Abi.ArgsInAt (inArgs ps fl d top) d top := by
  have hcls := clsOf_inArgs ps fl d top hfit hfl
  have hfit' := hfit
  simp only [regsFit, Bool.and_eq_true, decide_eq_true_eq] at hfit'
  obtain ⟨-, hk⟩ := hfit'
  have hw8 : ∀ w : Bits, w.n / 8 = w.bytes := fun w => by rw [bits_n_eq]; omega
  -- an argument not of class SSE is of an INTEGER parameter
  have hint : ∀ (i : Nat) (v : C.AbiVal), (inArgs ps fl d top)[i]? = some v → AbiClassify.isSse v = false → fl[i]? = some false := by
    intro i v hv hs
    have := AbiClassify.clsOf_getElem? hv
    rw [hcls, hs] at this; exact this
  refine AbiClassify.argsInAt_of_scalarSlots (fun v hv => ?_) (by rw [hcls]; simpa [maxSse, xmmRegs] using hk)
    (fun i v hv hs hlt => ?_) (fun i w x hv => ?_) (fun i v hv hs hge => ?_)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨p, b, hp, hb, ⟨x, -, he⟩ | ⟨hx, he⟩⟩ := inArgs_get (List.getElem?_eq_getElem hi) <;> rw [he]
    · cases b
      · exact .inl (bits_n_abi p.1)
      · exact .inr (hw i p hp hb)
    · cases b
      · exact .inl (bits_n_abi p.1)
      · have := inVal_sse (d := d) (top := top) (w := p.1) hfit hb; rw [hx] at this; cases this
  · have hb := hint i v hv hs
    rw [hcls] at hlt ⊢
    obtain ⟨R, hR⟩ : ∃ R, Backend.X64.argRegs[(fl.take i).count false]? = some R :=
      ⟨_, List.getElem?_eq_getElem (by simp only [Backend.X64.argRegs, List.length_cons, List.length_nil]; omega)⟩
    have hs' : (argSrcs fl)[i]? = some (some (.gpr R)) := by rw [argSrcs_getElem?, hb]; simp [hR]
    obtain ⟨p, b, -, hb', ⟨x, hx, rfl⟩ | ⟨hx, -⟩⟩ := inArgs_get hv <;> rw [hb] at hb' <;> cases hb' <;>
      rw [inVal_src hs'] at hx <;> cases hx
    refine ⟨_, _, rfl, ?_⟩
    rw [BitVec.toNat_setWidth, argRegs_argGpr d _ _ (argRegs_get _ _ R hR)]; rfl
  · obtain ⟨p, b, -, hb, ⟨y, hy, he⟩ | ⟨-, he⟩⟩ := inArgs_get hv
    · cases b
      · simp [Mx.abiOf] at he
      · simp only [Mx.abiOf, ↓reduceIte, C.AbiVal.sse.injEq] at he
        obtain ⟨rfl, hx⟩ := he
        rw [eq_of_heq hx, hcls]
        have hlt := AbiClassify.count_take_lt hb
        obtain ⟨r, hr⟩ : ∃ r, xmmRegs[(fl.take i).count true]? = some r :=
          ⟨_, List.getElem?_eq_getElem (by simp only [maxSse, xmmRegs, List.length_cons, List.length_nil] at hk ⊢; omega)⟩
        have hs : (argSrcs fl)[i]? = some (some (.xmm r)) := by rw [argSrcs_getElem?, hb]; simp [hr]
        rw [inVal_src hs] at hy
        cases hy
        exact xmmVal_xlo_at d hr _ (by cases p.1 <;> simp [Bits.n])
    · cases he
  · have hb := hint i v hv hs
    rw [hcls] at hge ⊢
    have hn : (argSrcs fl)[i]? = some none := by
      rw [argSrcs_getElem?, hb]
      simp [List.getElem?_eq_none (show Backend.X64.argRegs.length ≤ (fl.take i).count false by
        simp only [Backend.X64.argRegs, List.length_cons, List.length_nil]; omega)]
    have hiv : ∀ w, inVal fl d top i w = stackIn d top w ((fl.take i).count false - 6) := fun w => by
      simp [inVal, hn]
    obtain ⟨p, b, -, hb', ⟨x, hx, rfl⟩ | ⟨hx, rfl⟩⟩ := inArgs_get hv <;> rw [hb] at hb' <;> cases hb' <;>
      rw [hiv] at hx
    · simp only [stackIn] at hx
      split at hx
      · obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hx
        have hl : bs.length = p.1.bytes := (mapM_range_some _ _ hbs).1
        simp only [Mx.abiOf, Bool.false_eq_true, ↓reduceIte]
        refine .inr ⟨rfl, ?_, ?_⟩ <;> simp only [Abi.valWidth, hw8]
        · omega
        · rw [hbs, valBytes_ofBytes hl]
      · cases hx
    · refine .inl ⟨rfl, fun ⟨hle, hs⟩ => ?_⟩
      simp only [Abi.valWidth, hw8] at hle hs
      simp only [stackIn, hle, ite_true, Option.map_eq_none_iff] at hx
      rw [hx] at hs; cases hs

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
  /-- A function's parameters fit the supported System V layout: at most
  22 INTEGER ones, six in registers and up to 16 in stack eightbytes,
  and eight SSE ones, in `%xmm0`-`%xmm7` (the emitter's check,
  `regsFit_of`). -/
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
  simp only [ECtx.O, Mx.EnvStack.windows_top]; rw [pend_envTop h]; exact hr

/-- A waiting source's stack has no running chain above the call in. -/
theorem Pend.chainTop {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (B : Nat) : chainTop B stk = B := by
  cases h <;> rfl

theorem getElem?_idxOf {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    l[l.idxOf a]? = some a := by
  have hlt := List.idxOf_lt_length_of_mem h
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- **The `callIn` field**: the environment's memory mirrored
(`envMirror`), then the source's call in to the function's label
(`EntryAt`), or its fault when the frame does not fit (`PFault`), with
the arguments the low bits of the argument registers and the value
bytes of the readable stack slots (`inArgs`, `ArgsInAt`). A stack slot
that is not readable is an argument the environment did not pass
(`unread`), and the source's `envBad`: the arguments do not fit
(`Mx.argsFit`). A call in to an address where the units define no function
is the source's `envBad`, with no arguments: `C.CallInShape` admits any
there (docs/design/ABI-MATCH.md, section 3). -/
theorem emitSim_callIn {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E)
    (hg : E.I.base.guardLo ≤ E.I.base.stackLo) (hSh : ShapeStep E.I) (hEI : EntryIface E) :
    ∀ s ctl h stk m sp hp f d lo top ops t',
      OInv E.I (.wait s ctl h) → Match E (.wait s ctl h) (.wait stk m sp hp) →
      E.tgt.step (.wait s ctl h) (some (.callIn f d lo top ops)) t' →
      ∃ b s', LblBy E.EM (some (.callIn f d lo top ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s' := by
  intro s ctl h stk m sp hp f d' lo top ops t' hi hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  have hi' := hSh _ _ _ hi hst
  obtain ⟨hpend, hMA, hsp, hsub⟩ := hm
  have hWW := wait_windows hEA hg hpend
  subst hsp
  cases hst with
  | @callIn _ _ _ pc _ M' h' _ ra hours henv h16 hlo hbnd hfr hra hdm hdf =>
  have hmir := envMirror_windows hEA hsub (fun y hy => (hwf y (envRes_stk hy)).1.2)
    (fun y hy => (hwf y (envRes_stk hy)).2) hWW.1 hWW.2.1 hg hWW.2.2 hMA henv
  cases hfind : Mx.findByAddr E.P E.FL pc.toBitVec.toNat with
  | none =>
    have hlbl : LblBy E.EM (some (.callIn pc.toBitVec.toNat d' E.I.base.stackLo (Open.bound E.I ctl) ops))
        [.callIn pc.toBitVec.toNat [] ops E.I.base.stackLo (Abi.inWitness d')] :=
      Abi.EvMatch.one ⟨rfl, rfl, AbiClassify.argsInAt_of_regs (by simp) (by simp) (by simp), rfl, rfl⟩
    obtain ⟨-, hgood | hbad⟩ := hmir
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
        (Mx.Step.envBad (ev := .callIn _ [] ops _ _) ⟨.inl hfind, .inr (.inl ⟨m', hresp, hfind⟩)⟩), trivial⟩
    · exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
        (Mx.Step.envBad (ev := .callIn _ [] ops _ _) ⟨.inl hfind, .inl hbad⟩), trivial⟩
  | some p =>
  obtain ⟨u, fn⟩ := p
  obtain ⟨un, hu, hfm, hpcE⟩ := hEI.entry pc u fn hfind
  have hpl := hEI.pfltLen u un fn hu hfm
  have hlbl : LblBy E.EM (some (.callIn pc.toBitVec.toNat d' E.I.base.stackLo (Open.bound E.I ctl) ops))
      [.callIn pc.toBitVec.toNat (inArgs fn.params fn.pflt d' (Open.bound E.I ctl)) ops E.I.base.stackLo (Abi.inWitness d')] :=
    Abi.EvMatch.one ⟨rfl, rfl, argsInAt_inArgs fn.params fn.pflt d' _ (hEI.regsFit u un fn hu hfm) hpl
      (sse_param_width (hEI.sig u un fn hu hfm)), rfl, rfl⟩
  have hshape := argsShape_inArgs fn.params fn.pflt d' (Open.bound E.I ctl) hpl
  obtain ⟨hheap, hgood | hbad⟩ := hmir
  case inr =>
    exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
      (Mx.Step.envBad (ev := .callIn _ _ ops _ _) ⟨.inr ⟨u, fn, hfind, hshape⟩, .inl hbad⟩),
      trivial⟩
  -- a stack argument the environment did not pass: the source goes wrong
  by_cases hall : ∀ i p, fn.params[i]? = some p → (inVal fn.pflt d' (Open.bound E.I ctl) i p.1).isSome
  case neg =>
    have hfalse : Mx.argsFit fn.params fn.pflt (inArgs fn.params fn.pflt d' (Open.bound E.I ctl)) = false := by
      cases hfa : Mx.argsFit fn.params fn.pflt (inArgs fn.params fn.pflt d' (Open.bound E.I ctl)) with
      | false => rfl
      | true =>
        refine absurd (fun i p hp => ?_) hall
        cases hx : inVal fn.pflt d' (Open.bound E.I ctl) i p.1 with
        | some _ => rfl
        | none =>
          obtain ⟨b, hb⟩ : ∃ b, fn.pflt[i]? = some b :=
            ⟨_, List.getElem?_eq_getElem (by rw [hpl]; exact (List.getElem?_eq_some_iff.mp hp).1)⟩
          have hv : (inArgs fn.params fn.pflt d' (Open.bound E.I ctl))[i]? = some (.unread b p.1.n) := by
            rw [inArgs_getElem?, hp, hb]; simp [hx]
          have := argsFit_unread hfa _ (List.mem_of_getElem? hv)
          cases this
    obtain ⟨m', hresp, -⟩ := hgood
    exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _)
      (Mx.Step.envBad (ev := .callIn _ _ ops _ _) ⟨.inr ⟨u, fn, hfind, hshape⟩, .inr (.inr ⟨u, fn, m', hfind, hresp, hfalse⟩)⟩),
      trivial⟩
  have hin := inArgs_eq hall
  rw [hin] at hlbl
  have hlen' : fn.params.length ≤ (inXs fn.params fn.pflt d' (Open.bound E.I ctl)).length :=
    Nat.le_of_eq (inXs_length _ _ _ _).symm
  have hfit := argsFit_entry fn.params fn.pflt _ hpl hlen'
  have hfrm := hEI.frame u un fn hu hfm
  have hsh' : MemShape E.I M' := by rw [← hdm]; exact hi'.1
  have hbt := Pend.bound_le_top hpend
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
  have hlbl' : LblBy E.EM (some (.callIn pc.toBitVec.toNat d' E.I.base.stackLo (Open.bound E.I ctl) ops))
      [.callIn pc.toBitVec.toNat (entryArgs fn.params fn.pflt (inXs fn.params fn.pflt d' (Open.bound E.I ctl))) ops
        E.FL.stackLo (r + 8)] := by
    rw [hstk, ← hr]; exact hlbl
  have h16f := size_ge16 fn (E.al fn)
  by_cases hfits : E.FL.stackLo + (frameOf fn (E.al fn)).size ≤ r + 8
  case neg =>
    refine ⟨_, .fault, hlbl', plus_one (L := E.src) (l := some _) (Mx.Step.callInFault hresp hfind hfit hfrm henvsp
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
  let ρ := entryRegs fn.params (inXs fn.params fn.pflt d' (Open.bound E.I ctl)) dflt
  let a : Mx.Act := Mx.enter u fn fr (r + 8) (Open.bound E.I ctl) ρ
    (Bridge.Flat.heapDrop E.FL.stackLo (r + 8) (Bridge.Flat.heapAfter hp ops))
  refine ⟨_, .run a b.body b.term stk m', hlbl', plus_one (L := E.src) (l := some _)
    (Mx.Step.callIn hresp hfind hfit hfrm henvsp hfits hb
      (argsIn_entry dflt fn.params fn.pflt _ (hEI.paramsNodup u un fn hu hfm) hpl hlen')), ?_⟩
  have hok : FrameOK E a := ⟨⟨un, hu, hfm⟩, rfl, by show (r + 8) % 16 = 0; omega,
    by show E.I.base.stackLo ≤ r + 8 - (frameOf fn (E.al fn)).size; omega,
    by show (frameOf fn (E.al fn)).size ≤ r + 8; omega,
    by show r + 8 ≤ _; omega, hP.topLe⟩
  have hasp : a.sp = r + 8 - fr.size := rfl
  have hct := Pend.chainTop hpend a.base
  refine ⟨⟨?_, ?_, by rw [hct]; exact Nat.le_refl _, by show E.FL.stackLo ≤ r + 8 - (frameOf fn (E.al fn)).size; omega⟩, hdf,
    hMA'.mono fun x hx => ?_, fn.entry, b, 0, hb, rfl, rfl, Nat.zero_le _, .inr (.inl ?_)⟩
  · rw [hheap]; exact (Bridge.Flat.heapDrop_sublist _ _ _).trans (heapAfter_sublist ops hsub)
  · intro x hx h1 h2
    rw [hct] at h2
    have h2' : x < r + 8 := h2
    have := (Bridge.Flat.inHeap_heapDrop hx).2
    omega
  · rw [hdm]; refine hMA' x ?_
    rcases accReserved_false hx with hx | ⟨-, hw⟩
    · simp only [Bool.or_eq_false_iff] at hx
      simp [Mx.envReserved, hx.2]
    · simp [Mx.envReserved, hw]
  have hfidx : fidx E a = un.funcs.idxOf fn := by simp [fidx, a, Mx.enter, hu]
  refine ⟨rfl, rfl, by show pc = _; rw [hpcE, hfidx]; rfl, by show d'.regs.rsp.toNat + 8 = r + 8; omega,
    fun q hq => ?_, fun j p hj => ?_, fun v hv hnp => ?_, ?_⟩
  · obtain ⟨i, hpi, hsi⟩ := mem_paramSrcs.mp hq
    replace hpi : fn.params[i]? = some q.1 := hpi
    replace hsi : (argSrcs fn.pflt)[i]? = some (some q.2) := hsi
    refine entryRegs_param dflt fn.params _ (hEI.paramsNodup u un fn hu hfm) i q.1 _ hpi ?_
    rw [inXs_get, hpi]
    simp only [Option.map_some, inVal_src hsi, Option.getD_some]
  · obtain ⟨i, hpi, hbi, hci⟩ := stackParams_getElem?.mp hj
    replace hpi : fn.params[i]? = some p := hpi
    replace hbi : fn.pflt[i]? = some false := hbi
    replace hci : (fn.pflt.take i).count false = Backend.X64.argRegs.length + j := hci
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall _ p hpi)
    have hy' := hy
    rw [inVal_stack hbi hci] at hy'
    simp only [stackIn] at hy'
    split at hy'
    case isFalse => cases hy'
    rename_i hle
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hy'
    have hl : bs.length = p.1.bytes := (mapM_range_some _ _ hbs).1
    have hρ : a.regs p.2 = Val.zext p.1 (Mx.ofBytes bs) :=
      entryRegs_param dflt fn.params _ (hEI.paramsNodup u un fn hu hfm) _ p _ hpi
        (by rw [inXs_get, hpi]; simp only [Option.map_some, hy, Option.getD_some])
    rw [hρ, zext_ofBytes hl]
    have htl := hP.topLe
    refine ⟨?_, bs, ?_, rfl⟩
    · show r + 8 + 8 * j + p.1.bytes ≤ 2 ^ 64
      rw [hr] at hle; omega
    · show readBytes (byte d'.dmem) (r + 8 + 8 * j) p.1.bytes = some bs
      rw [← hr]; exact hbs
  · have hρv : entryRegs fn.params (inXs fn.params fn.pflt d' (Open.bound E.I ctl)) dflt v = dflt v := entryRegs_other dflt fn.params _ hnp
    refine homeIn_of (fun S hS => ?_) (fun k hk => ?_)
    · have hS' : (E.al fn).loc v = .reg S := hS
      show _ = entryRegs fn.params (inXs fn.params fn.pflt d' (Open.bound E.I ctl)) dflt v
      rw [hρv]; simp only [dflt, homeRegs, hS']
    · have hk' : (E.al a.fn).loc v = .spill k := hk
      show load64 d'.dmem (a.sp + (fctx E a).fr.spillOff k) = some (entryRegs fn.params (inXs fn.params fn.pflt d' (Open.bound E.I ctl)) dflt v)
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
    · rw [hdm]
      refine Pend.congrW hP.valid hN hpend fun y hy hy2 hw => hkeep y (by simp [Mx.envReserved, hy, hw]) ?_
      rcases Nat.lt_or_ge y (Open.envBound E.I ctl) with h2 | h2
      · rw [hWW.1 y hy2 h2] at hw; cases hw
      · exact h2


end VerifiedCC.Proof.Emit
