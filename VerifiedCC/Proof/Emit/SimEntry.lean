/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv

/-!
# Entries and continuations

* **The prologue** (`seq_grow`, `seq_params`, `entry_reach`): from the
  function's label after a call in or a call (`EntryAt`), the stack grows
  by the frame (`grow`, its probes reading mapped stack bytes, as the frame
  fits), the parameters are stored into their homes, and `jumpTo` reaches
  the entry block's first body position (`BodyAt`).
* **The result's store** (`cont_reach`): just after a call's `call`
  instruction (`ContAt`), `callRet` stores the result into its home and
  reaches the next body position.
* **`EntryCont`** (`entryCont_of_body`): both runs keep the source state,
  so the body position's simulation (`BodySim`) gives the start's
  (`evI_of_oreach`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Growing the stack -/

section Grow

variable {I : Image} {F : Fault → Prop}

theorem readBytes_one_of {m : DataMem} {x : Nat} (h : (byte m x).isSome) :
    ∃ bs, readBytes (byte m) x 1 = some bs := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  exact ⟨[b], by simp [readBytes, hb]⟩

section W
variable [Kraken.Labels] [SymbolResolver] {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `sub rsp, n` (any resolver). -/
theorem wp_subRsp' {n : Nat} (hp : I.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → WpF I s.dmem F Q (next d)) :
    WpF I s.dmem F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- The stack probe (any resolver). -/
theorem wp_probe' (hp : I.canExec p) {bs : List (BitVec 8)}
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = some bs)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, Nat.add_zero, loadInt_some hr]
  exact hn _

end W

/-- `growStep k`: `rsp` decreases by `k`, the probe reads a mapped byte. -/
theorem seq_growStep {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {k : Nat}
    (hS : Spans I pc (sized (growStep k)))
    (hm : (byte s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 k).toNat).isSome)
    (hQ : ∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 k → Q d) :
    SeqWp I F Q pc (sized (growStep k)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hr : (r64 .rsp : Reg .W64) = Reg.rsp := rfl
  rw [growStep, hr] at hS ⊢
  refine SeqWp.head ?_
  refine wp_subRsp' (n := k) hS.head fun d hd => ?_
  refine ⟨rfl, ?_⟩
  obtain ⟨hdr, hdm, hdf⟩ := hd
  have hrsp : d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 k := by rw [hdr, get64_set64_same]
  obtain ⟨bs, hbs⟩ := readBytes_one_of (m := d.dmem) (x := (d.regs.get64 .rsp).toNat) (by rw [hdm, hrsp]; exact hm)
  have hS2 := hS.tail
  rw [show atReg .rsp 0 = Ad .rsp 0 from atReg_eq .rsp 0] at hS2 ⊢
  refine SeqWp.one (wp_probe' hS2.head hbs fun st => ⟨rfl, hQ _ ?_ ?_⟩)
  · exact ⟨fun r hr => by
      show ({ d with status := st }).regs.get64 r = _
      simp only; rw [hdr, get64_set64_other _ (by simpa using hr)], hdm, hdf⟩
  · exact hrsp

theorem bv_sub_toNat {R : BitVec 64} {k : Nat} (h : k ≤ R.toNat) : (R - BitVec.ofNat 64 k).toNat = R.toNat - k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt h R.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega

/-- **`grow n`**: `rsp` decreases by `n`, every probe reading a mapped
byte of `[rsp - n, rsp)`. -/
theorem seq_grow : ∀ (n : Nat) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (grow n)) → n ≤ (s.regs.get64 .rsp).toNat →
    (∀ x, (s.regs.get64 .rsp).toNat - n ≤ x → x < (s.regs.get64 .rsp).toNat → (byte s.dmem x).isSome) →
    (∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 n → Q d) →
    SeqWp I F Q pc (sized (grow n)) s
  | n, Q, pc, s, hS, hn, hm, hQ => by
    rw [grow] at hS ⊢
    split
    · rename_i hle
      simp only [hle, dite_true] at hS
      split
      · rename_i h0
        subst h0
        exact SeqWp.nil (hQ s RegEffect.rfl' (by simp))
      · rename_i h0
        simp only [h0, ite_false] at hS
        refine seq_growStep hS (hm _ (by rw [bv_sub_toNat hn]; exact Nat.le_refl _) (by rw [bv_sub_toNat hn]; omega)) hQ
    · rename_i hle
      simp only [hle, dite_false] at hS
      have hg : guardSize ≤ (s.regs.get64 .rsp).toNat := by omega
      refine SeqWp.append' (seq_growStep (Spans.split hS).1
        (hm _ (by rw [bv_sub_toNat hg]; omega) (by rw [bv_sub_toNat hg]; unfold guardSize; omega)) fun d hd hdr => ?_)
      refine seq_grow (n - guardSize) (Spans.split hS).2 (by rw [hdr, bv_sub_toNat hg]; omega)
        (fun x h1 h2 => by rw [hd.dmem]; rw [hdr, bv_sub_toNat hg] at h1 h2; exact hm x (by omega) (by omega))
        fun e he her => hQ e ?_ ?_
      · exact RegEffect.comp hd he (by simp) (by simp)
      · rw [her, hdr, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.lt_of_not_le hle))]
termination_by n => n
decreasing_by unfold guardSize at *; omega


/-! ## The parameters into their homes -/

/-- One parameter's move: `rax := r`, zero-extended, into `v`'s home. -/
def paramMove (c : FCtx) (q : (Bits × Mx.VReg) × Reg64) : Code :=
  movReg .rax q.2 :: zext q.1.1 .rax ++ c.stV q.1.2 .rax

theorem prologue_eq (c : FCtx) (params : List (Bits × Mx.VReg)) :
    prologue c params = grow (c.fr.size - 8) ++ c.fr.saves.flatMap (fun (r, o) => stRsp (c.fr.rspOff o) r) ++
      (params.zip argRegs).flatMap (paramMove c) := by
  unfold prologue paramMove; rfl

/-- **One parameter's move** (a spill home `k`): the home's slot gets the
zero-extended register; only `rax` and `r11` change. -/
theorem seq_paramMove {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {q : (Bits × Mx.VReg) × Reg64} {k : Nat} (hk : c.a.loc q.1.2 = .spill k)
    (hS : Spans I pc (sized (paramMove c q))) (hr : q.2 ≠ .rsp)
    (hfr : FrameOk I s c.fr) (hoff : c.fr.spillOff k + 8 ≤ c.fr.size)
    (hQ : ∀ e, e.df = s.df → RegsKeep s e [.rax, .r11] →
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.spillOff k)) 8
        (Val.zext q.1.1 (s.regs.get64 q.2)).toInt → Q e) :
    SeqWp I F Q pc (sized (paramMove c q)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold paramMove at hS ⊢
  refine SeqWp.head (wp_mov64 hS.head ⟨rfl, ?_⟩)
  have hS' := hS.tail
  generalize hs1 : { s with regs := s.regs.set64 .rax (s.regs.get64 q.2) } = s1
  have h1rsp : s1.regs.get64 .rsp = s.regs.get64 .rsp := by rw [← hs1]; simp
  have h1rax : s1.regs.get64 .rax = s.regs.get64 q.2 := by rw [← hs1]; simp
  have h1k : RegsKeep s s1 [.rax] := by
    rw [← hs1]; intro r hr'; exact get64_set64_other _ (by simpa using hr') _
  have h1m : s1.dmem = s.dmem := by rw [← hs1]
  have h1df : s1.df = s.df := by rw [← hs1]
  refine seq_then (P := fun d => RegEffect s1 d [.rax] ∧ d.regs.get64 .rax = Val.zext q.1.1 (s.regs.get64 q.2)) hS'
    (fun hS1 hK => seq_zext hS1 fun d hd hdv => hK d ⟨hd, by rw [hdv, h1rax]⟩) fun d ⟨hd, hdv⟩ hS2 => ?_
  have hdrsp : d.regs.get64 .rsp = s.regs.get64 .rsp := by rw [hd.regs .rsp (by simp), h1rsp]
  have hfr' : FrameOk I d c.fr := hfr.keep hdrsp (fun a ha => by rw [hd.dmem, h1m]; exact ha)
  refine seq_stV hS2 (by decide) (fun k' hk' => ?_) fun e he => ?_
  · rw [hk] at hk'; cases hk'; exact hfr'.slot hoff
  · obtain ⟨hedf, he'⟩ := he
    rw [hk] at he'
    obtain ⟨hek, hem⟩ := he'
    refine hQ e (by rw [hedf, hd.df, h1df]) (fun r hr' => ?_) ?_
    · have h1 : r ≠ .rax := fun h => hr' (by simp [h])
      have h2 : r ≠ .r11 := fun h => hr' (by simp [h])
      rw [hek r (by simpa using h2), hd.regs r (by simpa using h1), h1k r (by simpa using h1)]
    · rw [hem, hdrsp, hdv, hd.dmem, h1m]

theorem byte_storeInt8_isSome' (m : DataMem) {A : Nat} (x : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) {a : Nat}
    (h : (byte m a).isSome) : (byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt) a).isSome :=
  byte_storeInt8_isSome m x hA h

/-- **The parameter moves**: each parameter's slot gets its zero-extended
argument register, every other byte is kept, only `rax` and `r11` change. -/
theorem seq_params {c : FCtx} (hc : ∀ v, c.a.loc v = .spill v.id) :
    ∀ (ps : List ((Bits × Mx.VReg) × Reg64)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ps.flatMap (paramMove c))) →
    (∀ q ∈ ps, q.2 ≠ .rax ∧ q.2 ≠ .r11 ∧ q.2 ≠ .rsp) →
    FrameOk I s c.fr → (∀ q ∈ ps, c.fr.spillOff q.1.2.id + 8 ≤ c.fr.size) →
    ps.Pairwise (fun q q' => c.fr.spillOff q.1.2.id + 8 ≤ c.fr.spillOff q'.1.2.id ∨
      c.fr.spillOff q'.1.2.id + 8 ≤ c.fr.spillOff q.1.2.id) →
    (∀ d, d.df = s.df → RegsKeep s d [.rax, .r11] →
      (∀ x, (∀ q ∈ ps, ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id + 8)) → byte d.dmem x = byte s.dmem x) →
      (∀ q ∈ ps, load64 d.dmem ((s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id) =
        some (Val.zext q.1.1 (s.regs.get64 q.2))) → Q d) →
    SeqWp I F Q pc (sized (ps.flatMap (paramMove c))) s
  | [], Q, pc, s, _, _, _, _, _, hQ => SeqWp.nil (hQ s rfl (RegsKeep.refl _ _) (fun _ _ => rfl) (by simp))
  | q :: ps, Q, pc, s, hS, hr, hfr, hoff, hpw, hQ => by
    rw [List.flatMap_cons] at hS ⊢
    have hA : (s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id + 8 ≤ 2 ^ 64 := by
      have := hfr.1; have := hoff q (by simp); omega
    refine seq_then (P := fun e => e.df = s.df ∧ RegsKeep s e [.rax, .r11] ∧
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.spillOff q.1.2.id)) 8
        (Val.zext q.1.1 (s.regs.get64 q.2)).toInt) hS
      (fun hS1 hK => seq_paramMove (hc _) hS1 (hr q (by simp)).2.2 hfr (hoff q (by simp))
        fun e h1 h2 h3 => hK e ⟨h1, h2, h3⟩) fun e ⟨hedf, hek, hem⟩ hS2 => ?_
    have hersp : e.regs.get64 .rsp = s.regs.get64 .rsp := hek .rsp (by simp)
    have hfr' : FrameOk I e c.fr := hfr.keep hersp fun a ha => by rw [hem]; exact byte_storeInt8_isSome' _ _ hA ha
    have hpw' := List.pairwise_cons.mp hpw
    refine seq_params hc ps hS2 (fun q' hq' => hr q' (by simp [hq'])) hfr' (fun q' hq' => hoff q' (by simp [hq']))
      hpw'.2 fun d hddf hdk hdb hdl => hQ d (by rw [hddf, hedf]) (hek.trans hdk) (fun x hx => ?_) ?_
    · rw [hersp] at hdb
      rw [hdb x (fun q' hq' => hx q' (by simp [hq'])), hem]
      exact byte_storeInt8_out _ _ hA (by have := hx q (by simp); omega)
    · intro q' hq'
      rw [hersp] at hdl hdb
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [load64_congr (m' := e.dmem) (fun i hi => hdb _ (fun q'' hq'' => by
          have := hpw'.1 q'' hq''; omega)), hem]
        exact load64_storeInt_same _ _ hA
      · have := hr q' (by simp [hq'])
        rw [hdl q' hq', hek q'.2 (by simp [this.1, this.2.1])]


end Grow

end VerifiedCC.Proof.Emit
