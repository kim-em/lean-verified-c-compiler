/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.VaSpill

/-!
# Entries and continuations

* **The prologue** (`seq_grow`, `seq_params`, `entry_reach`): from the
  function's label after a call in or a call (`EntryAt`), the stack grows
  by the frame (`grow`, its probes reading mapped stack bytes, as the frame
  fits), the parameters are stored into their homes, and `jumpTo` reaches
  the entry block's first body position (`BodyAt`).
* **The result's store** (`cont_reach`): just after a call's `call`
  instruction or a volatile load's access (`ContAt`), `callRet` stores
  the result, if it has a destination, into its home (every other home
  already holds its value) and reaches the next body position.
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

variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

theorem readBytes_one_of {m : DataMem} {x : Nat} (h : (byte m x).isSome) :
    ∃ bs, readBytes (byte m) x 1 = some bs := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  exact ⟨[b], by simp [readBytes, hb]⟩

/-- `growStep k`: `rsp` decreases by `k`, the probe reads a mapped byte. -/
theorem seq_growStep {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {k : Nat}
    (hS : Spans I pc (sized (growStep k)))
    (hm : (byte s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 k).toNat).isSome)
    (hav : NatAv Av (s.regs.get64 .rsp - BitVec.ofNat 64 k).toNat 1)
    (hQ : ∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 k → Q d) :
    SeqWpA I F Av Q pc (sized (growStep k)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hr : (r64 .rsp : Reg .W64) = Reg.rsp := rfl
  rw [growStep, hr] at hS ⊢
  refine SeqWpA.head ?_
  refine wp_subRsp' (n := k) hS.head fun d hd hz => ?_
  refine ⟨⟨rfl, ?_⟩, trivial⟩
  obtain ⟨hdr, hdm, hdf⟩ := hd
  have hrsp : d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 k := by rw [hdr, get64_set64_same]
  obtain ⟨bs, hbs⟩ := readBytes_one_of (m := d.dmem) (x := (d.regs.get64 .rsp).toNat) (by rw [hdm, hrsp]; exact hm)
  have hS2 := hS.tail
  rw [show atReg .rsp 0 = Ad .rsp 0 from atReg_eq .rsp 0] at hS2 ⊢
  refine SeqWpA.one (wp_probe' hS2.head hbs (by rw [hrsp]; exact hav) fun st => ⟨⟨rfl, hQ _ ?_ ?_⟩, trivial⟩)
  · exact ⟨fun r hr => by
      show ({ d with status := st }).regs.get64 r = _
      simp only; rw [hdr, get64_set64_other _ (by simpa using hr)], hdm, hdf,
      fun r _ => by simp only [hz]⟩
  · exact hrsp

theorem bv_sub_toNat {R : BitVec 64} {k : Nat} (h : k ≤ R.toNat) : (R - BitVec.ofNat 64 k).toNat = R.toNat - k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt h R.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega

/-- **`grow n`**: `rsp` decreases by `n`, every probe reading a mapped
byte of `[rsp - n, rsp)`. -/
theorem seq_grow : ∀ (n : Nat) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (grow n)) → n ≤ (s.regs.get64 .rsp).toNat →
    (∀ x, (s.regs.get64 .rsp).toNat - n ≤ x → x < (s.regs.get64 .rsp).toNat → (byte s.dmem x).isSome) →
    (∀ x, (s.regs.get64 .rsp).toNat - n ≤ x → x < (s.regs.get64 .rsp).toNat → NatAv Av x 1) →
    (∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 n → Q d) →
    SeqWpA I F Av Q pc (sized (grow n)) s
  | n, Q, pc, s, hS, hn, hm, hav, hQ => by
    rw [grow] at hS ⊢
    split
    · rename_i hle
      simp only [hle, dite_true] at hS
      split
      · rename_i h0
        subst h0
        exact SeqWpA.nil (hQ s RegEffect.rfl' (by simp))
      · rename_i h0
        simp only [h0, ite_false] at hS
        refine seq_growStep hS (hm _ (by rw [bv_sub_toNat hn]; exact Nat.le_refl _) (by rw [bv_sub_toNat hn]; omega))
          (hav _ (by rw [bv_sub_toNat hn]; exact Nat.le_refl _) (by rw [bv_sub_toNat hn]; omega)) hQ
    · rename_i hle
      simp only [hle, dite_false] at hS
      have hg : guardSize ≤ (s.regs.get64 .rsp).toNat := by omega
      refine SeqWpA.append' (seq_growStep (Spans.split hS).1
        (hm _ (by rw [bv_sub_toNat hg]; omega) (by rw [bv_sub_toNat hg]; unfold guardSize; omega))
        (hav _ (by rw [bv_sub_toNat hg]; omega) (by rw [bv_sub_toNat hg]; unfold guardSize; omega)) fun d hd hdr => ?_)
      refine seq_grow (n - guardSize) (Spans.split hS).2 (by rw [hdr, bv_sub_toNat hg]; omega)
        (fun x h1 h2 => by rw [hd.dmem]; rw [hdr, bv_sub_toNat hg] at h1 h2; exact hm x (by omega) (by omega))
        (fun x h1 h2 => by rw [hdr, bv_sub_toNat hg] at h1 h2; exact hav x (by omega) (by omega))
        fun e he her => hQ e ?_ ?_
      · exact RegEffect.comp hd he (by simp) (by simp)
      · rw [her, hdr, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.lt_of_not_le hle))]
termination_by n => n
decreasing_by unfold guardSize at *; omega

/-! ## The parameters into their homes -/

theorem prologue_eq (c : FCtx) (params : List (Bits × Mx.VReg)) (fl : List Bool) :
    prologue c params fl = grow (c.fr.size - 8) ++ c.fr.saves.flatMap (fun (r, o) => stRsp (c.fr.rspOff o) r) ++
      vaSpill c ++ (paramSrcs params fl).flatMap (paramMove c) ++
      (stackParams params fl).zipIdx.flatMap (fun q => stackParamMove c q.1.1 q.1.2 (c.fr.size + 8 * q.2)) := rfl

/-- `rax :=` the 64 bits of a parameter's register (`srcMove`; `movq`
from a vector register). -/
theorem seq_srcMove {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {q : ArgSrc}
    {cs : Code} (hS : Spans I pc (sized (srcMove q :: cs)))
    (h : Spans I (pc + .ofNat (dirSize (srcMove q))) (sized cs) →
      SeqWp I F Q (pc + .ofNat (dirSize (srcMove q))) (sized cs) { s with regs := s.regs.set64 .rax (srcVal s q) }) :
    SeqWp I F Q pc (sized (srcMove q :: cs)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases q with
  | gpr r => exact SeqWp.head (wp_mov64 hS.head ⟨rfl, h hS.tail⟩)
  | xmm r => exact seq_fromX hS h

theorem noAcc_srcMove (q : ArgSrc) : NoAccDir (srcMove q) := by
  cases q <;> simp only [srcMove] <;> noacc

/-- **One parameter's move**: `rax` gets the argument register, then
its zero-extension; the store into the home follows (`StoredHome`),
writing no vector register. -/
theorem seq_paramMove {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {q : (Bits × Mx.VReg) × ArgSrc} (hS : Spans I pc (sized (paramMove c q))) (hW : HomeWritable c I s q.1.2)
    (hav : HomeAv c Av s q.1.2)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax] ∧ StoredHome c m e q.1.2 (Val.zext q.1.1 (srcVal s q.2)) ∧
      e.zmms = m.zmms) → Q e) :
    SeqWpA I F Av Q pc (sized (paramMove c q)) s := by
  unfold paramMove at hS ⊢
  refine seq_thenA (a := [srcMove q.2]) (P := fun d => d = { s with regs := s.regs.set64 .rax (srcVal s q.2) }) hS
    (fun hS0 hK0 => SeqWp.toA_noAcc (NoAccCode.cons (noAcc_srcMove q.2) trivial)
      (seq_srcMove (cs := []) hS0 fun _ => SeqWp.nil (hK0 _ rfl))) fun s1 hs1 hS' => ?_
  have h1rax : s1.regs.get64 .rax = srcVal s q.2 := by rw [hs1]; simp
  have h1 : RegEffect s s1 [.rax] := by
    rw [hs1]; exact ⟨fun r hr' => get64_set64_other _ (by simpa using hr') _, rfl, rfl, fun _ _ => rfl⟩
  refine seq_thenA (P := fun d => RegEffect s1 d [.rax] ∧ d.regs.get64 .rax = Val.zext q.1.1 (srcVal s q.2)) hS'
    (fun hS1 hK => seq_zextA hS1 fun d hd hdv => hK d ⟨hd, by rw [hdv, h1rax]⟩) fun d ⟨hd, hdv⟩ hS2 => ?_
  have hdm : RegEffect s d [.rax] := RegEffect.comp h1 hd (fun _ h => h) (fun _ h => h)
  refine seq_stVZA hS2 (by decide) (hW.keep hdm (by simp)) (hav.keep hdm (by simp)) fun e he hz =>
    hQ e ⟨d, hdm, ?_, hz⟩
  rw [← hdv]; exact he

/-- What a parameter's register must be for the moves: an INTEGER one
other than `rax`, `r11` and the register homes `vs` use; an SSE one
among `%xmm0`-`%xmm7`. -/
def SrcOk (c : FCtx) (vs : List Mx.VReg) : ArgSrc → Prop
  | .gpr r => r ≠ .rax ∧ r ≠ .r11 ∧ ∀ v ∈ vs, ∀ S, c.a.loc v = .reg S → S ≠ r
  | .xmm r => r ∈ xmmRegs

theorem byte_storeInt8_isSome' (m : DataMem) {A : Nat} (x : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) {a : Nat}
    (h : (byte m a).isSome) : (byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt) a).isSome :=
  byte_storeInt8_isSome m x hA h

/-- **The parameter moves**: each parameter's home gets its zero-extended
argument register; the bytes outside the parameters' spill slots, the
registers but `rax`, `r11` and the parameters' register homes, the SSE
argument registers (`ZKeep`), and the other homes are kept. -/
theorem seq_params {c : FCtx} {vs : List Mx.VReg} :
    ∀ (ps : List ((Bits × Mx.VReg) × ArgSrc)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ps.flatMap (paramMove c))) →
    HomesFit c (s.regs.get64 .rsp) vs → FrameOk I s c.fr → FrameAv Av s c.fr →
    (∀ q ∈ ps, q.1.2 ∈ vs ∧ SrcOk c vs q.2) →
    (ps.map (·.1.2)).Nodup →
    (∀ d, FrameOk I d c.fr → d.df = s.df → d.regs.get64 .rsp = s.regs.get64 .rsp →
      (∀ r, r ≠ .rax → r ≠ .r11 → (∀ q ∈ ps, ∀ S, c.a.loc q.1.2 = .reg S → r ≠ S) →
        d.regs.get64 r = s.regs.get64 r) →
      (∀ x, (∀ q ∈ ps, ∀ k, c.a.loc q.1.2 = .spill k → ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8)) → byte d.dmem x = byte s.dmem x) →
      (∀ v ∈ vs, v ∉ ps.map (·.1.2) → ∀ y, HomeVal c s v y → HomeVal c d v y) →
      (∀ q ∈ ps, HomeVal c d q.1.2 (Val.zext q.1.1 (srcVal s q.2))) → ZKeep s d → Q d) →
    SeqWpA I F Av Q pc (sized (ps.flatMap (paramMove c))) s
  | [], Q, pc, s, _, _, hfr, _, _, _, hQ =>
    SeqWpA.nil (hQ s hfr rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h) (by simp) (ZKeep.refl _))
  | q :: ps, Q, pc, s, hS, hf, hfr, hFA, hq, hnd, hQ => by
    rw [List.flatMap_cons] at hS ⊢
    obtain ⟨hqv, -⟩ := hq q (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hW : HomeWritable c I s q.1.2 := fun k hk => hfr.slot (by
      have := (hf.spill _ hqv k hk).1; unfold Frame.spillOff Frame.rspOff; omega)
    have hav : HomeAv c Av s q.1.2 := hFA.home fun k hk => by
      have := (hf.spill _ hqv k hk).1; unfold Frame.spillOff Frame.rspOff; omega
    refine seq_thenA (P := fun e => ∃ m, RegEffect s m [.rax] ∧
      StoredHome c m e q.1.2 (Val.zext q.1.1 (srcVal s q.2)) ∧ e.zmms = m.zmms) hS
      (fun hS1 hK => seq_paramMove hS1 hW hav hK) fun e ⟨m, hm, he, hez0⟩ hS2 => ?_
    have hez : ZKeep s e := hm.zmms.trans (ZKeep.of_eq hez0)
    have hmsp : m.regs.get64 .rsp = s.regs.get64 .rsp := hm.regs .rsp (by simp)
    have hesp : e.regs.get64 .rsp = s.regs.get64 .rsp := by rw [he.rsp (hf.safe.not_rsp hqv), hmsp]
    have hf' : HomesFit c (e.regs.get64 .rsp) vs := by rw [hesp]; exact hf
    have hA : ∀ k, c.a.loc q.1.2 = .spill k → (m.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ 2 ^ 64 :=
      fun k hk => by rw [hmsp]; exact (hf.spill _ hqv k hk).2
    have hbyte : ∀ x, (∀ k, c.a.loc q.1.2 = .spill k → ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8)) → byte e.dmem x = byte s.dmem x := by
      intro x hx
      cases hk : c.a.loc q.1.2 with
      | reg S => rw [he.dmem_reg hk, hm.dmem]
      | spill k => rw [he.byte_out hk (hA k hk) x (by rw [hmsp]; exact hx k hk), hm.dmem]
    have hfr' : FrameOk I e c.fr := hfr.keep hesp fun x hx => by
      cases hk : c.a.loc q.1.2 with
      | reg S => rw [he.dmem_reg hk, hm.dmem]; exact hx
      | spill k =>
        obtain ⟨-, he'⟩ := he
        simp only [hk] at he'
        rw [he'.2]; exact byte_storeInt8_isSome _ _ (hA k hk) (by rw [hm.dmem]; exact hx)
    have hkeep : ∀ r, r ≠ .rax → r ≠ .r11 → (∀ S, c.a.loc q.1.2 = .reg S → r ≠ S) →
        e.regs.get64 r = s.regs.get64 r := by
      intro r h1 h2 h3
      obtain ⟨-, he'⟩ := he
      rw [← hm.regs r (by simpa using h1)]
      split at he'
      · rename_i S hS; rw [he'.1, get64_set64_other _ (h3 S hS)]
      · exact he'.1 r (by simpa using h2)
    have hother : ∀ v ∈ vs, v ≠ q.1.2 → ∀ y, HomeVal c s v y → HomeVal c e v y := by
      intro v hv hne y hy
      have hy' : HomeVal c m v y := HomeVal.keep hm (hf.safe.homeOut hv (by simp [scratchRegs])) hy
      refine he.homeVal_other hy' (fun S' hS' => ⟨fun e' => hf.safe v hv S' hS' (by rw [e']; simp [scratch]),
        fun S hS e' => ?_⟩) (fun k' hk' => ⟨hf.safe.not_rsp hqv, fun k hk => ?_⟩)
      · subst e'; exact hne (hf.inj v hv _ hqv (hS'.trans hS.symm))
      · rw [hmsp]
        refine ⟨(hf.spill _ hqv k hk).2, ?_⟩
        have hkk : k ≠ k' := fun e' => hne (hf.inj v hv _ hqv (by rw [hk', hk, e']))
        have h1 := (hf.spill _ hqv k hk).1
        have h2 := (hf.spill v hv k' hk').1
        unfold Frame.spillOff Frame.rspOff
        omega
    refine seq_params ps hS2 hf' hfr' (hFA.keep hesp) (fun q' hq' => hq q' (by simp [hq'])) hnd'.2
      fun d h0 h1 h2 h3 h4 h5 h6 h7 => hQ d h0 (h1.trans (he.1.trans hm.df)) (h2.trans hesp) ?_ ?_ ?_ ?_
        (hez.trans h7)
    · intro r hra hr11 hr
      rw [h3 r hra hr11 (fun q' hq' => hr q' (by simp [hq'])), hkeep r hra hr11 (hr q (by simp))]
    · intro x hx
      rw [hesp] at h4
      rw [h4 x (fun q' hq' => hx q' (by simp [hq'])), hbyte x (hx q (by simp))]
    · intro v hv hn y hy
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      exact h5 v hv hn.2 y (hother v hv hn.1 y hy)
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact h5 _ hqv hnd'.1 _ (he.homeVal hA)
      · have hsv : srcVal e q'.2 = srcVal s q'.2 := by
          obtain ⟨-, hok'⟩ := hq q' (by simp [hq'])
          obtain ⟨p', src⟩ := q'
          cases src with
          | gpr r =>
            obtain ⟨hqa', hq11', hqh'⟩ := hok'
            exact hkeep r hqa' hq11' (fun S hS e' => hqh' _ hqv S hS e'.symm)
          | xmm r => exact xlo_of_zkeep hez hok'
        rw [← hsv]
        exact h6 q' hq'

/-! ## The stack parameters into their homes -/

theorem rsp_add_toNat {R : BitVec 64} {n : Nat} (h : R.toNat + n < 2 ^ 64) :
    (R + BitVec.ofNat 64 n).toNat = R.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

theorem bits_bytes_pos (w : Bits) : 0 < w.bytes := by cases w <;> decide

/-- **One stack parameter's move**: `rcx := rsp + n`, `rax :=` the
`w`-bit value at `[rcx]`, zero-extended (`StackParam`), then the store
into the home (`StoredHome`). -/
theorem seq_stackParamMove {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {w : Bits} {v : Mx.VReg} {n : Nat} {x : BitVec 64}
    (hS : Spans I pc (sized (stackParamMove c w v n))) (hW : HomeWritable c I s v) (hav : HomeAv c Av s v)
    (hx : StackParam s.dmem ((s.regs.get64 .rsp).toNat + n) w x)
    (hxa : NatAv Av ((s.regs.get64 .rsp).toNat + n) w.bytes)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rcx, .rax] ∧ StoredHome c m e v x) → Q e) :
    SeqWpA I F Av Q pc (sized (stackParamMove c w v n)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  obtain ⟨hA, bs, hbs, rfl⟩ := hx
  have hpos := bits_bytes_pos w
  unfold stackParamMove at hS ⊢
  refine seq_thenA (P := fun d => RegEffect s d [.rcx, .rax] ∧ d.regs.get64 .rax = Mx.ofBytes bs) hS
    (fun hS1 hK => seq_thenA (P := fun d => RegEffect s d [.rcx] ∧
        (d.regs.get64 .rcx).toNat = (s.regs.get64 .rsp).toNat + n) hS1
      (fun hS2 hK2 => seq_leaRspA hS2 (by decide) fun st => hK2 _ ⟨RegEffect.setRegSt (by simp), by
        rw [get64_set64_same]; exact rsp_add_toNat (by omega)⟩)
      fun d ⟨hd, hdc⟩ hS3 => seq_loadAtA hS3 (by rw [hdc, hd.dmem, kw_bytes]; exact hbs)
        (by rw [hdc, kw_bytes]; exact hxa) fun e he hev =>
        hK e ⟨RegEffect.comp hd he (by simp) (by simp), by
          rw [hev, ldVal_eq w bs (by rw [← kw_bytes]; exact (mapM_range_some _ _ (by rw [kw_bytes]; exact hbs)).1)]⟩)
    fun d ⟨hd, hdv⟩ hS4 => seq_stVA hS4 (by decide) (hW.keep hd (by simp)) (hav.keep hd (by simp)) fun e he =>
      hQ e ⟨d, hd, by rw [← hdv]; exact he⟩

/-- **The stack parameters' moves** (the prologue's last part): each
parameter's home gets the value of its stack slot, `rsp + size + 8 j`
(the frame base plus `8 j`, `StackParam`), which no earlier move writes
(the homes are in the frame, below the base); the bytes outside the
parameters' spill slots, the registers but `rax`, `rcx`, `r11` and the
parameters' register homes, and the other homes are kept. -/
theorem seq_stackParams {c : FCtx} {vs : List Mx.VReg} (xv : (Bits × Mx.VReg) × Nat → BitVec 64) :
    ∀ (ps : List ((Bits × Mx.VReg) × Nat)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ps.flatMap fun q => stackParamMove c q.1.1 q.1.2 (c.fr.size + 8 * q.2))) →
    HomesFit c (s.regs.get64 .rsp) vs → FrameOk I s c.fr → FrameAv Av s c.fr →
    (∀ q ∈ ps, q.1.2 ∈ vs ∧
      StackParam s.dmem ((s.regs.get64 .rsp).toNat + (c.fr.size + 8 * q.2)) q.1.1 (xv q)) →
    (∀ q ∈ ps, NatAv Av ((s.regs.get64 .rsp).toNat + (c.fr.size + 8 * q.2)) q.1.1.bytes) →
    (ps.map (·.1.2)).Nodup →
    (∀ d, d.df = s.df → d.regs.get64 .rsp = s.regs.get64 .rsp →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → (∀ q ∈ ps, ∀ S, c.a.loc q.1.2 = .reg S → r ≠ S) →
        d.regs.get64 r = s.regs.get64 r) →
      (∀ x, (∀ q ∈ ps, ∀ k, c.a.loc q.1.2 = .spill k → ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8)) → byte d.dmem x = byte s.dmem x) →
      (∀ v ∈ vs, v ∉ ps.map (·.1.2) → ∀ y, HomeVal c s v y → HomeVal c d v y) →
      (∀ q ∈ ps, HomeVal c d q.1.2 (xv q)) → Q d) →
    SeqWpA I F Av Q pc (sized (ps.flatMap fun q => stackParamMove c q.1.1 q.1.2 (c.fr.size + 8 * q.2))) s
  | [], Q, pc, s, _, _, _, _, _, _, _, hQ =>
    SeqWpA.nil (hQ s rfl rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h) (by simp))
  | q :: ps, Q, pc, s, hS, hf, hfr, hFA, hq, hqa, hnd, hQ => by
    rw [List.flatMap_cons] at hS ⊢
    obtain ⟨hqv, hqx⟩ := hq q (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hW : HomeWritable c I s q.1.2 := fun k hk => hfr.slot (by
      have := (hf.spill _ hqv k hk).1; unfold Frame.spillOff Frame.rspOff; omega)
    have hav : HomeAv c Av s q.1.2 := hFA.home fun k hk => by
      have := (hf.spill _ hqv k hk).1; unfold Frame.spillOff Frame.rspOff; omega
    refine seq_thenA (P := fun e => ∃ m, RegEffect s m [.rcx, .rax] ∧ StoredHome c m e q.1.2 (xv q)) hS
      (fun hS1 hK => seq_stackParamMove hS1 hW hav hqx (hqa q (by simp)) hK) fun e ⟨m, hm, he⟩ hS2 => ?_
    have hmsp : m.regs.get64 .rsp = s.regs.get64 .rsp := hm.regs .rsp (by simp)
    have hesp : e.regs.get64 .rsp = s.regs.get64 .rsp := by rw [he.rsp (hf.safe.not_rsp hqv), hmsp]
    have hf' : HomesFit c (e.regs.get64 .rsp) vs := by rw [hesp]; exact hf
    have hA : ∀ k, c.a.loc q.1.2 = .spill k → (m.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ 2 ^ 64 :=
      fun k hk => by rw [hmsp]; exact (hf.spill _ hqv k hk).2
    have hbyte : ∀ x, (∀ k, c.a.loc q.1.2 = .spill k → ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8)) → byte e.dmem x = byte s.dmem x := by
      intro x hx
      cases hk : c.a.loc q.1.2 with
      | reg S => rw [he.dmem_reg hk, hm.dmem]
      | spill k => rw [he.byte_out hk (hA k hk) x (by rw [hmsp]; exact hx k hk), hm.dmem]
    -- the homes' bytes are below the frame base, the stack slots at or above it
    have hbase : ∀ x, (s.regs.get64 .rsp).toNat + c.fr.size ≤ x → byte e.dmem x = byte s.dmem x := by
      intro x hx
      refine hbyte x fun k hk hin => ?_
      have := (hf.spill _ hqv k hk).1
      unfold Frame.spillOff Frame.rspOff at hin; omega
    have hfr' : FrameOk I e c.fr := hfr.keep hesp fun x hx => by
      cases hk : c.a.loc q.1.2 with
      | reg S => rw [he.dmem_reg hk, hm.dmem]; exact hx
      | spill k =>
        obtain ⟨-, he'⟩ := he
        simp only [hk] at he'
        rw [he'.2]; exact byte_storeInt8_isSome _ _ (hA k hk) (by rw [hm.dmem]; exact hx)
    have hkeep : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → (∀ S, c.a.loc q.1.2 = .reg S → r ≠ S) →
        e.regs.get64 r = s.regs.get64 r := by
      intro r h1 h1' h2 h3
      obtain ⟨-, he'⟩ := he
      rw [← hm.regs r (by simp [h1, h1'])]
      split at he'
      · rename_i S hS; rw [he'.1, get64_set64_other _ (h3 S hS)]
      · exact he'.1 r (by simpa using h2)
    have hother : ∀ v ∈ vs, v ≠ q.1.2 → ∀ y, HomeVal c s v y → HomeVal c e v y := by
      intro v hv hne y hy
      have hy' : HomeVal c m v y := HomeVal.keep hm (hf.safe.homeOut hv (by simp [scratchRegs])) hy
      refine he.homeVal_other hy' (fun S' hS' => ⟨fun e' => hf.safe v hv S' hS' (by rw [e']; simp [scratch]),
        fun S hS e' => ?_⟩) (fun k' hk' => ⟨hf.safe.not_rsp hqv, fun k hk => ?_⟩)
      · subst e'; exact hne (hf.inj v hv _ hqv (hS'.trans hS.symm))
      · rw [hmsp]
        refine ⟨(hf.spill _ hqv k hk).2, ?_⟩
        have hkk : k ≠ k' := fun e' => hne (hf.inj v hv _ hqv (by rw [hk', hk, e']))
        have h1 := (hf.spill _ hqv k hk).1
        have h2 := (hf.spill v hv k' hk').1
        unfold Frame.spillOff Frame.rspOff
        omega
    have hq' : ∀ q' ∈ ps, q'.1.2 ∈ vs ∧
        StackParam e.dmem ((e.regs.get64 .rsp).toNat + (c.fr.size + 8 * q'.2)) q'.1.1 (xv q') := by
      intro q' hq'
      obtain ⟨hv', hA', bs, hbs, hx⟩ := hq q' (by simp [hq'])
      refine ⟨hv', by rw [hesp]; exact hA', bs, ?_, hx⟩
      rw [hesp, readBytes_congr (m' := byte s.dmem) fun i _ => hbase _ (by omega)]
      exact hbs
    refine seq_stackParams xv ps hS2 hf' hfr' (hFA.keep hesp) hq'
      (fun q' hq'' => by rw [hesp]; exact hqa q' (by simp [hq''])) hnd'.2
      fun d h1 h2 h3 h4 h5 h6 => hQ d (h1.trans (he.1.trans hm.df)) (h2.trans hesp) ?_ ?_ ?_ ?_
    · intro r hra hrc hr11 hr
      rw [h3 r hra hrc hr11 (fun q' hq' => hr q' (by simp [hq'])), hkeep r hra hrc hr11 (hr q (by simp))]
    · intro x hx
      rw [hesp] at h4
      rw [h4 x (fun q' hq' => hx q' (by simp [hq'])), hbyte x (hx q (by simp))]
    · intro v hv hn y hy
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      exact h5 v hv hn.2 y (hother v hv hn.1 y hy)
    · intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact h5 _ hqv hnd'.1 _ (he.homeVal hA)
      · exact h6 q' hq'

/-- **The saves**: each save slot gets its register; the bytes outside
the save slots and the registers but `r11` are kept. -/
theorem seq_saves (fr : Frame) :
    ∀ (sv : List (Reg64 × Nat)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (sv.flatMap fun (r, o) => stRsp (fr.rspOff o) r)) →
    (∀ q ∈ sv, q.1 ≠ .r11) → FrameOk I s fr → FrameAv Av s fr → (∀ q ∈ sv, fr.rspOff q.2 + 8 ≤ fr.size) →
    sv.Pairwise (fun q q' => fr.rspOff q.2 + 8 ≤ fr.rspOff q'.2 ∨ fr.rspOff q'.2 + 8 ≤ fr.rspOff q.2) →
    (∀ d, FrameOk I d fr → d.df = s.df → RegsKeep s d [.r11] →
      (∀ x, (∀ q ∈ sv, ¬ ((s.regs.get64 .rsp).toNat + fr.rspOff q.2 ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + fr.rspOff q.2 + 8)) → byte d.dmem x = byte s.dmem x) →
      (∀ q ∈ sv, load64 d.dmem ((s.regs.get64 .rsp).toNat + fr.rspOff q.2) = some (s.regs.get64 q.1)) →
      d.zmms = s.zmms → Q d) →
    SeqWpA I F Av Q pc (sized (sv.flatMap fun (r, o) => stRsp (fr.rspOff o) r)) s
  | [], Q, pc, s, _, _, hfr, _, _, _, hQ => SeqWpA.nil (hQ s hfr rfl (RegsKeep.refl _ _) (fun _ _ => rfl) (by simp) rfl)
  | (r, o) :: sv, Q, pc, s, hS, hr, hfr, hFA, hoff, hpw, hQ => by
    simp only [List.flatMap_cons] at hS ⊢
    have hr0 : r ≠ .r11 := hr (r, o) (by simp)
    have ho0 : fr.rspOff o + 8 ≤ fr.size := hoff (r, o) (by simp)
    have hA : (s.regs.get64 .rsp).toNat + fr.rspOff o + 8 ≤ 2 ^ 64 := by have := hfr.1; omega
    obtain ⟨hm, hW⟩ := hfr.slot ho0
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm
    refine seq_thenA (P := fun e => RegsKeep s e [.r11] ∧ e.df = s.df ∧
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + fr.rspOff o)) 8
        (s.regs.get64 r).toInt ∧ e.zmms = s.zmms) hS
      (fun hS1 hK => seq_stRspA hS1 hr0 hold hW (hFA.at ho0) fun rg hrg => hK _ ⟨by
        rcases hrg with rfl | rfl
        · exact RegsKeep.refl _ _
        · intro r' hr'; exact get64_set64_other _ (by simpa using hr') _, rfl, rfl, rfl⟩)
      fun e ⟨hek, hedf, hem, hez⟩ hS2 => ?_
    have hersp : e.regs.get64 .rsp = s.regs.get64 .rsp := hek .rsp (by simp)
    have hfr' : FrameOk I e fr := hfr.keep hersp fun a ha => by rw [hem]; exact byte_storeInt8_isSome _ _ hA ha
    have hpw' := List.pairwise_cons.mp hpw
    refine seq_saves fr sv hS2 (fun q hq => hr q (by simp [hq])) hfr' (hFA.keep hersp)
      (fun q hq => hoff q (by simp [hq])) hpw'.2
      fun d hdfr hddf hdk hdb hdl hdz => hQ d hdfr (by rw [hddf, hedf]) (hek.trans hdk) (fun x hx => ?_) ?_
        (hdz.trans hez)
    · rw [hersp] at hdb
      rw [hdb x (fun q hq => hx q (by simp [hq])), hem]
      exact byte_storeInt8_out _ _ hA (by have := hx (r, o) (by simp); simp only at this; omega)
    · intro q hq
      rw [hersp] at hdl hdb
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [load64_congr (m' := e.dmem) (fun i hi => hdb _ (fun q' hq' => by
          have := hpw'.1 q' hq'; omega)), hem]
        exact load64_storeInt_same _ _ hA
      · rw [hdl q hq, hek q.1 (by simp [hr q (by simp [hq])])]

/-! ## The code at a function's label -/

/-- A function's whole code is runnable at its entry index, under any
boundary whose innermost call in returns to foreign code. -/
theorem placed_func_run {E : ECtx} (hP : Placed E) {u fi : Nat} {un : Mx.Unit} {f : Mx.Func}
    {ctl : List Open.Ctl} (hu : E.P[u]? = some un) (hf : un.funcs[fi]? = some f) (henv : EnvForeign E.I ctl) :
    ORunnable E.I ctl (E.pl.entry u fi) (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f))) := by
  intro m c hm hc
  by_cases hz : c.size = 0
  · exact .inr hz
  · refine .inl ?_
    rcases hP.kinds u un fi f hu hf m c hc with ⟨i, hdc⟩ | hz'
    · obtain ⟨hat, hours, hfor⟩ := hP.plain u un fi f hu hf m c hc i hdc
      refine ⟨i, hdc, hat, hours, ?_⟩
      rintro ⟨sv, ra, ctl', rfl, hra⟩
      exact instr_ne_foreignRet hat hfor (henv sv ra ctl' rfl) hra
    · exact absurd hz' hz

theorem allI_growStep (k : Nat) : AllI (growStep k) := AllI.two _ _

theorem allI_grow : ∀ n, AllI (grow n)
  | n => by
    rw [grow]
    split
    · split
      · exact AllI.nil
      · exact allI_growStep _
    · exact (allI_growStep _).append (allI_grow _)
termination_by n => n
decreasing_by unfold guardSize at *; omega

theorem allI_paramMove (c : FCtx) (q : (Bits × Mx.VReg) × ArgSrc) : AllI (paramMove c q) := by
  unfold paramMove
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · obtain ⟨p, src⟩ := q
    cases src <;> exact ⟨_, rfl⟩
  · exact ((allI_zext _ _).append (allI_stV _ _ _)) d hd

theorem allI_jumpTo (l : Kraken.Label) : AllI (jumpTo l) := by
  rw [jumpTo_eq]; exact AllI.two _ _

end Grow

/-! ## The prologue's run -/

/-- The functions' parameters are distinct registers (`Mx.Func.Ok`'s
`params`), with a class each (the class list's length, `Mx.Func.Ok`),
and fit the System V placement (`regsFit`, checked by `unitChecks`, from
`Bounds`): at most 22 INTEGER ones, six in registers and the rest in
stack eightbytes, and eight SSE ones, all in registers. A hypothesis
until `Mx.Ok` of the units is a premise. -/
def ParamsFit (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
    (f.params.map (·.2)).Nodup ∧ regsFit f.pflt = true ∧ f.pflt.length = f.params.length

theorem pairwise_zip_fst {α β : Type} {R : α → α → Prop} :
    ∀ (l : List α) (l' : List β), l.Pairwise R → (l.zip l').Pairwise (fun p q => R p.1 q.1)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: l, y :: l', h => by
    rw [List.pairwise_cons] at h
    rw [List.zip_cons_cons, List.pairwise_cons]
    exact ⟨fun q hq => h.1 q.1 (List.of_mem_zip hq).1, pairwise_zip_fst l l' h.2⟩

theorem argRegs_ne {r : Reg64} (h : r ∈ Backend.X64.argRegs) : r ≠ .rax ∧ r ≠ .r11 ∧ r ≠ .rsp := by
  simp only [Backend.X64.argRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem argRegs_allocatable {r : Reg64} (h : r ∈ allocatable) : r ≠ .rax ∧ r ≠ .r11 ∧ r ≠ .rsp := by
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem allocatable_ne_rcx {r : Reg64} (h : r ∈ allocatable) : r ≠ .rcx := by
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The element of `l.zipIdx` at `q` is `l[q.2]`. -/
theorem zipIdx_get {α : Type} {l : List α} {q : α × Nat} (h : q ∈ l.zipIdx) : l[q.2]? = some q.1 := by
  obtain ⟨x, i⟩ := q
  exact List.mk_mem_zipIdx_iff_getElem?.mp h

theorem stack_zipIdx_mem {ps : List (Bits × Mx.VReg)} {fl : List Bool} {q : (Bits × Mx.VReg) × Nat}
    (h : q ∈ (stackParams ps fl).zipIdx) : q.1 ∈ ps :=
  stackParams_mem (List.mem_of_getElem? (zipIdx_get h))

theorem mem_zip_of_idx {α β : Type} {l : List α} {l' : List β} {j : Nat} {x : α} {y : β}
    (h1 : l[j]? = some x) (h2 : l'[j]? = some y) : (x, y) ∈ l.zip l' := by
  have : (l.zip l')[j]? = some (x, y) := by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩
  exact List.mem_of_getElem? this

theorem idx_of_mem_le {α β : Type} {l : List α} {l' : List β} (hl : l.length ≤ l'.length) {x : α}
    (h : x ∈ l) : ∃ (j : Nat) (y : β), l[j]? = some x ∧ l'[j]? = some y := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  have hjl : j < l.length := by
    rcases Nat.lt_or_ge j l.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; cases hj
  exact ⟨j, l'[j], hj, List.getElem?_eq_getElem (by omega)⟩

theorem addrOf_placed {I : Image} :
    ∀ {j : Nat} {code : List (Kraken.Sized Directive)}, PlacedAt I j code →
      I.exe.addrOf j + .ofNat (codeSize code) = I.exe.addrOf (j + code.length)
  | j, [], _ => by simp [codeSize]
  | j, c :: cs, hP => by
    obtain ⟨hc, hP'⟩ := hP.cons
    have ih := addrOf_placed hP'
    rw [← addrOf_succ_eq hc] at ih
    rw [show j + (c :: cs).length = j + 1 + cs.length by simp; omega, ← ih]
    simp only [codeSize, List.map_cons, List.sum_cons, int64_ofNat_add, Int64.add_assoc]

/-- What the prologue's straight-line part leaves, from `s` (`rsp` just
below the return address): `rsp` at `a.sp`, the registers but `rax`,
`rcx`, `r11` and the parameters' register homes kept, the bytes outside
the save slots, the parameters' spill slots and a variadic function's
register save area kept, each save slot
holding its register, each register parameter's home its zero-extended
argument register (`paramSrcs`, `srcVal`), and each stack parameter's
home its value (`stackParams`), and a variadic function's register save
area the argument registers' bytes (`VaImage`, `vaSpill`: each INTEGER
argument register's eight bytes, and the low eight bytes of each
16-byte vector slot). -/
def ProPost (E : ECtx) (a : Mx.Act) (s d : MachineData) : Prop :=
  d.df = s.df ∧ (d.regs.get64 .rsp).toNat = a.sp ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → r ≠ .rsp →
      (∀ q ∈ a.fn.params, ∀ S, (E.al a.fn).loc q.2 = .reg S → r ≠ S) →
      d.regs.get64 r = s.regs.get64 r) ∧
    (∀ x, ¬ SaveByte E a x → ¬ VaByte E a x → (∀ q ∈ a.fn.params, ∀ k, (E.al a.fn).loc q.2 = .spill k →
      ¬ (a.sp + (fctx E a).fr.spillOff k ≤ x ∧ x < a.sp + (fctx E a).fr.spillOff k + 8)) →
      byte d.dmem x = byte s.dmem x) ∧
    (∀ r, (fctx E a).fr.va = some r → VaImage d.dmem (a.base - r) s) ∧
    (∀ r o, (r, o) ∈ (fctx E a).fr.saves → load64 d.dmem (a.base - o) = some (s.regs.get64 r)) ∧
    (∀ q ∈ paramSrcs a.fn.params a.fn.pflt,
      HomeIn (fctx E a) d.regs.get64 d.dmem a.sp q.1.2 (Val.zext q.1.1 (srcVal s q.2))) ∧
    (∀ (j : Nat) (p : Bits × Mx.VReg), (stackParams a.fn.params a.fn.pflt)[j]? = some p →
      HomeIn (fctx E a) d.regs.get64 d.dmem a.sp p.2 (a.regs p.2))

/-- The spill slots of two virtual registers of a valid assignment are
apart. -/
theorem slot_apart {E : ECtx} {a : Mx.Act} (hV : (E.al a.fn).Valid a.fn) {v v' : Mx.VReg}
    (hv : v ∈ a.fn.vregs) (hv' : v' ∈ a.fn.vregs) (hne : v ≠ v') {k k' : Nat}
    (hk : (E.al a.fn).loc v = .spill k) (hk' : (E.al a.fn).loc v' = .spill k') :
    (fctx E a).fr.spillOff k + 8 ≤ (fctx E a).fr.spillOff k' ∨
      (fctx E a).fr.spillOff k' + 8 ≤ (fctx E a).fr.spillOff k := by
  have hkk : k ≠ k' := fun e => hne (hV.inj v hv v' hv' (by rw [hk, hk', e]))
  show (Frame.ofFunc a.fn (E.al a.fn)).spillOff k + 8 ≤ (Frame.ofFunc a.fn (E.al a.fn)).spillOff k' ∨
      (Frame.ofFunc a.fn (E.al a.fn)).spillOff k' + 8 ≤ (Frame.ofFunc a.fn (E.al a.fn)).spillOff k
  have := spill_disjoint_spill (f := a.fn) (a := E.al a.fn) hkk
  have := spill_in (a := E.al a.fn) (spill_lt hv hk)
  have := spill_in (a := E.al a.fn) (spill_lt hv' hk')
  rw [spillOff_eq, spillOff_eq]; omega

/-- A spill slot of a virtual register lies in the frame. -/
theorem slot_size {E : ECtx} {a : Mx.Act} {v : Mx.VReg} (hv : v ∈ a.fn.vregs) {k : Nat}
    (hk : (E.al a.fn).loc v = .spill k) : (fctx E a).fr.spillOff k + 8 ≤ (fctx E a).fr.size :=
  spillOff_add8 (a := E.al a.fn) (spill_lt hv hk)

theorem allocatable_ne_arg {S r : Reg64} (hS : S ∈ allocatable) (hr : r ∈ Backend.X64.argRegs) : S ≠ r := by
  simp only [allocatable, Backend.X64.argRegs, List.mem_cons, List.not_mem_nil, or_false] at hS hr
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem param_vreg {f : Mx.Func} {p : Bits × Mx.VReg} (hp : p ∈ f.params) : p.2 ∈ f.vregs := by
  simp only [Mx.Func.vregs, List.mem_append, List.mem_map]; exact .inl ⟨p, hp, rfl⟩

/-- **The prologue runs to the entry block** (`EntryCore` to `BodyAt`):
memory changes only on the save slots and the parameters' spill slots,
which are reserved, and on a variadic function's register save area,
which the memory mask `R` leaves out (`hRa`: no byte outside `R` is in
it, `VaByte`); the caller's callee-saved registers move to the save
slots, where `callerView` reads them, and the register save area holds
the spilled argument registers (`VaImage`). -/
theorem entry_reach {E : ECtx} (hP : Placed E) (hI : TermInv E) (hPF : ParamsFit E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame}
    {m : Mx.FMem} {R : Nat → Bool} {l : IR.Label} {k : Nat} {b : Mx.Block}
    (hRa : ∀ x, R x = false → a.reserved x = false ∧ ¬ VaByte E a x)
    (hMA : MemAgree E h R s.data.dmem m) (hsh : MemShape E.I s.data.dmem)
    (hb : a.fn.block a.fn.entry = some b) (hent : EntryCore E s a l k stk ctl) :
    ∃ n, OReachIn E.I E.X.volRanges ctl h (fun t => BodyAt E t a a.fn.entry 0 stk ctl ∧ t.data.df = s.data.df ∧
      MemAgree E h R t.data.dmem m ∧
      ∀ r, (fctx E a).fr.va = some r → VaImage t.data.dmem (a.base - r) s.data) n s := by
  obtain ⟨rfl, rfl, hpc0, hrsp8, hpar, hstk, hstkT, hhom, hrest⟩ := hent
  have hok' := hrest.frameOK
  have hV := hP.valid.of hok'
  have hok := hrest.frameOK
  have hin := hok.frameIn
  have hspS := hok.sp
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  obtain ⟨hnd, hfit6, hflen⟩ := hPF a.unit un a.fn hu hfm
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hfr]; rfl
  have h16 := size_ge16 a.fn (E.al a.fn)
  generalize hS0 : (Frame.ofFunc a.fn (E.al a.fn)).size = S at hsz h16
  have hspS : a.sp + S = a.base := by rw [hspS]; have := hin.2.1; omega
  have hfS : (fctx E a).fr.size = S := hS0
  have h176 : C.vaRegSaveSize = 176 := rfl
  have hvaS : ∀ r, (fctx E a).fr.va = some r → r ≤ S ∧ 184 ≤ r := by
    intro r hr
    have hr' : (Frame.ofFunc a.fn (E.al a.fn)).va = some r := hr
    have := (va_at hr').2.2.1
    have := va_ge hr'
    have L' := ofFunc_layout a.fn (E.al a.fn)
    have := L'.spillBase; have := L'.edgeBase; have := L'.edgeEnd; rw [← hS0]; omega
  generalize hcdef : sctxOf (E.opts a.unit) (E.fns a.unit) (fidx E a) a.fn (E.al a.fn) = c
  have hcf : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  -- the code
  generalize hL : blockLabel (E.opts a.unit) (fidx E a) a.fn.entry = L
  have hcode : emitFunc (E.opts a.unit) (E.fns a.unit) (fidx E a) a.fn (E.al a.fn) =
      entryLabels (E.opts a.unit) (fidx E a) a.fn ++ (prologue c.toFCtx a.fn.params a.fn.pflt ++ jumpTo L) ++
        (blocksCode c 0 a.fn.blocks ++ trampsCode c 0 a.fn.blocks ++ [.label (endLabel (E.opts a.unit) (fidx E a))]) := by
    rw [emitFunc_eq, hcdef, hL]; simp only [List.append_assoc]
  have hpl := hP.func a.unit un (fidx E a) a.fn hu hf
  have hrun := placed_func_run hP hu hf henv
  rw [hcode, sized_append, sized_append] at hpl hrun
  have hlab := hpl.append.1.append.1
  have hpl2 := hpl.append.1.append.2
  have hrun2 := hrun.append.1.append.2
  have hpc : s.pc = E.I.base.exe.addrOf
      (E.pl.entry a.unit (fidx E a) + (sized (entryLabels (E.opts a.unit) (fidx E a) a.fn)).length) := by
    rw [entryLabels_addr hlab, hpc0]; rfl
  generalize E.pl.entry a.unit (fidx E a) + (sized (entryLabels (E.opts a.unit) (fidx E a) a.fn)).length = j
    at hpl2 hrun2 hpc
  -- the straight-line part and the jump
  rw [hcf] at hpl2 hrun2
  generalize hPdef : prologue (fctx E a) a.fn.params a.fn.pflt = P at hpl2 hrun2
  have hsplit : sized (P ++ jumpTo L) = sized (P ++ [leaLabel .r11 L]) ++ [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := by
    rw [jumpTo_eq]; simp [sized]
  have hPe : P = grow (S - 8) ++ ((fctx E a).fr.saves.flatMap (fun (r, o) => stRsp ((fctx E a).fr.rspOff o) r) ++
      (vaSpill (fctx E a) ++ ((paramSrcs a.fn.params a.fn.pflt).flatMap (paramMove (fctx E a)) ++
        (stackParams a.fn.params a.fn.pflt).zipIdx.flatMap
          (fun q => stackParamMove (fctx E a) q.1.1 q.1.2 ((fctx E a).fr.size + 8 * q.2))))) := by
    rw [← hPdef, prologue_eq]; simp only [List.append_assoc]
    show grow ((Frame.ofFunc a.fn (E.al a.fn)).size - 8) ++ _ = _
    rw [hS0]
  have hAll : AllI (P ++ jumpTo L) := by
    rw [hPe]
    exact ((allI_grow _).append ((allI_flatMap fun ⟨r, o⟩ _ => allI_stRsp _ _).append ((allI_vaSpill _).append
      ((allI_flatMap fun q _ => allI_paramMove _ q).append
        (allI_flatMap fun q _ => ((allI_leaRsp _ _).append (allI_loadAt _ _)).append (allI_stV _ _ _)))))).append
      (allI_jumpTo L)
  have hS := spans_of_allI hP.good hAll hpl2 hrun2
  obtain ⟨hSP, hSJ⟩ := Spans.split hS
  rw [hsplit] at hpl2 hrun2
  have hlA : @Kraken.label! E.I.base.exe.labels L = E.addr (E.pl.body a.unit (fidx E a) a.fn.entry 0) :=
    Kraken.Labels.label!_of_label? (hL ▸ hI.labels a.unit un (fidx E a) a.fn a.fn.entry b hu hf hb)
  -- the saves' facts
  have hsv : ∀ q ∈ (fctx E a).fr.saves, q.2 ≤ S ∧ 16 ≤ q.2 ∧ q.1 ∈ allocatable := by
    rintro ⟨r, o⟩ hq
    have h1 := save_at hq; have h2 := save_below_ret hq
    have L' := ofFunc_layout a.fn (E.al a.fn)
    have := L'.edgeEnd; rw [L'.edgeBase] at this
    refine ⟨?_, by omega, saves_allocatable hq⟩
    rw [← hS0]; show o ≤ (Frame.ofFunc a.fn (E.al a.fn)).size; omega
  have hspw : (fctx E a).fr.saves.Pairwise (fun q q' => (fctx E a).fr.rspOff q.2 + 8 ≤ (fctx E a).fr.rspOff q'.2 ∨
      (fctx E a).fr.rspOff q'.2 + 8 ≤ (fctx E a).fr.rspOff q.2) := by
    have hnds : (fctx E a).fr.saves.Nodup := by
      have H : ((fctx E a).fr.saves.map Prod.fst).Nodup := by
        rw [show (fctx E a).fr = Frame.ofFunc a.fn (E.al a.fn) from rfl, saves_fst]; exact usedSaved_nodup _ _
      exact (List.pairwise_map.mp H).imp fun {x y} (hne : x.1 ≠ y.1) (e : x = y) => hne (e ▸ rfl)
    refine List.Pairwise.imp_of_mem ?_ hnds
    rintro ⟨r, o⟩ ⟨r', o'⟩ hq hq' hne
    have := save_disjoint hq hq' hne
    have := hsv _ hq; have := hsv _ hq'
    simp only at *
    unfold Frame.rspOff; omega
  -- the run
  let J : MachineState → Prop := fun t => ∃ d, ProPost E a s.data d ∧
    t = ⟨{ d with regs := d.regs.set64 .r11 (@Kraken.label! E.I.base.exe.labels L).toBitVec },
      @Kraken.label! E.I.base.exe.labels L⟩
  have hbase : a.base ≤ 2 ^ 64 := Nat.le_trans hin.2.2.1 hin.2.2.2
  have hrspS : S - 8 ≤ (s.data.regs.get64 .rsp).toNat := by omega
  have hrsp1 : ((s.data.regs.get64 .rsp) - BitVec.ofNat 64 (S - 8)).toNat = a.sp := by
    rw [bv_sub_toNat hrspS]; omega
  have hw : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges)
      (JumpWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges)
        (E.I.base.exe.addrOf (j + (sized (P ++ [leaLabel .r11 L])).length))
        ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) (E.I.base.exe.addrOf j) (sized (P ++ [leaLabel .r11 L])) s.data := by
    have hend : E.I.base.exe.addrOf (j + (sized (P ++ [leaLabel .r11 L])).length) =
        E.I.base.exe.addrOf j + .ofNat (codeSize (sized P)) + .ofNat (dirSize (leaLabel .r11 L)) := by
      rw [← addrOf_placed hpl2.append.1, sized_append, Int64.add_assoc, ← int64_ofNat_add]
      simp [codeSize, sized]
    rw [hend]
    refine SeqWpA.append' ?_
    subst hPe
    refine seq_thenA (P := fun d => RegEffect s.data d [.rsp] ∧
      d.regs.get64 .rsp = s.data.regs.get64 .rsp - BitVec.ofNat 64 (S - 8)) hSP
      (fun hS1 hK => seq_grow (S - 8) hS1 hrspS (fun x h1 h2 => hsh.2.1 x (by have := hin.1; omega)
        (by have := hin.2.2.1; omega))
        (fun x h1 h2 => natAv_stack hP (by have := hin.1; omega) (by have := hin.2.2.1; omega))
        fun d h1 h2 => hK d ⟨h1, h2⟩) fun d1 ⟨hd1, hd1r⟩ hS2 => ?_
    have hd1sp : (d1.regs.get64 .rsp).toNat = a.sp := by rw [hd1r, hrsp1]
    have hFO : FrameOk E.I.base d1 (fctx E a).fr := by
      refine ⟨by rw [hfS, hd1sp]; omega, fun x h1 h2 => ?_⟩
      rw [hd1sp, hfS] at h2
      rw [hd1sp] at h1
      rw [hd1.dmem]
      exact ⟨hsh.2.1 x (by have := hin.1; omega) (by have := hin.2.2.1; omega),
        hP.stackRW x (by have := hin.1; omega) (by have := hin.2.2.1; omega)⟩
    refine seq_thenA (P := fun d2 => FrameOk E.I.base d2 (fctx E a).fr ∧ d2.df = d1.df ∧ RegsKeep d1 d2 [.r11] ∧
      (∀ x, (∀ q ∈ (fctx E a).fr.saves, ¬ ((d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2 ≤ x ∧
        x < (d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2 + 8)) → byte d2.dmem x = byte d1.dmem x) ∧
      (∀ q ∈ (fctx E a).fr.saves, load64 d2.dmem ((d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2) =
        some (d1.regs.get64 q.1)) ∧ d2.zmms = d1.zmms) hS2
      (fun hS3 hK => seq_saves (fctx E a).fr _ hS3 (fun q hq => (argRegs_allocatable (hsv q hq).2.2).2.1) hFO
        (frameAv_at hP hok' hd1sp)
        (fun q hq => by have := hsv q hq; unfold Frame.rspOff; omega) hspw
        fun d h0 h1 h2 h3 h4 h5 => hK d ⟨h0, h1, h2, h3, h4, h5⟩)
      fun d2a ⟨hFO2a, h2dfa, h2ka, h2ba, h2la, h2za⟩ hS4a => ?_
    -- the register save area spill
    have hd2ar : d2a.regs.get64 .rsp = d1.regs.get64 .rsp := h2ka .rsp (by simp)
    have hd2asp : (d2a.regs.get64 .rsp).toNat = a.sp := by rw [hd2ar, hd1sp]
    have hvaF : ∀ r, (fctx E a).fr.va = some r → (fctx E a).fr.rspOff r + 176 ≤ (fctx E a).fr.size ∧
        ((d2a.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff r) % 16 = 0 := by
      intro r hr
      have hr' : (Frame.ofFunc a.fn (E.al a.fn)).va = some r := hr
      have hat := va_at hr'
      have hge := va_ge hr'
      have h176 : C.vaRegSaveSize = 176 := rfl
      have hb16 : a.base % 16 = 0 := hok'.2.2.1.1
      have hS16 : S % 16 = 0 := by rw [← hS0]; exact size_mod16 _ _
      have hrS : r ≤ S := by
        have L' := ofFunc_layout a.fn (E.al a.fn)
        have := L'.spillBase; have := L'.edgeBase; have := L'.edgeEnd; rw [← hS0]; omega
      unfold Frame.rspOff; rw [hfS, hd2asp]
      omega
    have hsvR : ∀ q ∈ (fctx E a).fr.saves, ∀ r, (fctx E a).fr.va = some r →
        (fctx E a).fr.rspOff q.2 + 8 ≤ (fctx E a).fr.rspOff r := by
      rintro ⟨rg, o⟩ hq r hr
      have hr' : (Frame.ofFunc a.fn (E.al a.fn)).va = some r := hr
      have := (va_at hr').2.2.1
      have := (save_at (f := a.fn) (a := E.al a.fn) hq).1
      have := hsv _ hq
      simp only at *
      unfold Frame.rspOff; rw [hfS]; omega
    refine seq_thenA (P := fun d2 => FrameOk E.I.base d2 (fctx E a).fr ∧ d2.df = d1.df ∧ RegsKeep d1 d2 [.r11] ∧
      (∀ x, (∀ q ∈ (fctx E a).fr.saves, ¬ ((d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2 ≤ x ∧
        x < (d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2 + 8)) →
        (∀ r, (fctx E a).fr.va = some r → ¬ ((d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff r ≤ x ∧
          x < (d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff r + 176)) → byte d2.dmem x = byte d1.dmem x) ∧
      (∀ q ∈ (fctx E a).fr.saves, load64 d2.dmem ((d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2) =
        some (d1.regs.get64 q.1)) ∧ d2.zmms = d1.zmms ∧
      (∀ r, (fctx E a).fr.va = some r →
        VaImage d2.dmem ((d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff r) d1)) hS4a
      (fun hS5 hK => seq_vaSpill (fctx E a) hS5 hFO2a (frameAv_at hP hok' hd2asp) hvaF
        fun d h0 h1 h2 h3 h4 h5 => hK d ⟨h0, h1.trans h2dfa, h2ka.trans h2, fun x hx hxr => by
          rw [h4 x (by rw [hd2ar]; exact hxr), h2ba x hx], fun q hq => by
          rw [load64_congr (m' := d2a.dmem) (fun i hi => h4 _ (fun r hr hin => by
            have := hsvR q hq r hr; rw [hd2ar] at hin; omega))]
          exact h2la q hq, h3.trans h2za, fun r hr => by
          rw [← hd2ar]
          exact VaImage.congr (fun R hR => h2ka R (by
            simp only [Backend.X64.argRegs, List.mem_cons, List.not_mem_nil, or_false] at hR
            rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) (ZKeep.of_eq h2za) (h5 r hr)⟩)
      fun d2 ⟨hFO2, h2df, h2k, h2b, h2l, h2z, h2v⟩ hS4 => ?_
    have hd2r : d2.regs.get64 .rsp = d1.regs.get64 .rsp := h2k .rsp (by simp)
    have hd2sp : (d2.regs.get64 .rsp).toNat = a.sp := by rw [hd2r, hd1sp]
    have hhf : HomesFit (fctx E a) (d2.regs.get64 .rsp) a.fn.vregs :=
      homesFit_of_valid hV (by rw [hd2sp]; show a.sp + (Frame.ofFunc a.fn (E.al a.fn)).size ≤ 2 ^ 64; omega)
    have hzip : ((paramSrcs a.fn.params a.fn.pflt).map (·.1.2)).Nodup := by
      rw [show (fun q : (Bits × Mx.VReg) × ArgSrc => q.1.2) = (fun p : Bits × Mx.VReg => p.2) ∘ Prod.fst from rfl,
        ← List.map_map]
      exact hnd.sublist ((paramSrcs_fst_sublist _ _).map _)
    have hz2 : ZKeep s.data d2 := hd1.zmms.trans (ZKeep.of_eq h2z)
    have hsr : ∀ r, r ≠ .r11 → r ≠ .rsp → d2.regs.get64 r = s.data.regs.get64 r := fun r h1 h2 => by
      rw [h2k r (by simpa using h1), hd1.regs r (by simpa using h2)]
    -- the bytes at and above the frame base are the entry's
    have hsave_lt : ∀ q ∈ (fctx E a).fr.saves, (d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff q.2 + 8 ≤ a.base := by
      intro q hq
      have := hsv q hq
      unfold Frame.rspOff; rw [hd1sp, hfS]; omega
    refine seq_thenA (P := fun d3 => FrameOk E.I.base d3 (fctx E a).fr ∧ d3.df = d2.df ∧
        d3.regs.get64 .rsp = d2.regs.get64 .rsp ∧
        (∀ r, r ≠ .rax → r ≠ .r11 → (∀ q ∈ paramSrcs a.fn.params a.fn.pflt, ∀ S,
          (fctx E a).a.loc q.1.2 = .reg S → r ≠ S) → d3.regs.get64 r = d2.regs.get64 r) ∧
        (∀ x, (∀ q ∈ paramSrcs a.fn.params a.fn.pflt, ∀ k, (fctx E a).a.loc q.1.2 = .spill k →
          ¬ ((d2.regs.get64 .rsp).toNat + (fctx E a).fr.spillOff k ≤ x ∧
            x < (d2.regs.get64 .rsp).toNat + (fctx E a).fr.spillOff k + 8)) → byte d3.dmem x = byte d2.dmem x) ∧
        (∀ v ∈ a.fn.vregs, v ∉ (paramSrcs a.fn.params a.fn.pflt).map (·.1.2) → ∀ y,
          HomeVal (fctx E a) d2 v y → HomeVal (fctx E a) d3 v y) ∧
        (∀ q ∈ paramSrcs a.fn.params a.fn.pflt,
          HomeVal (fctx E a) d3 q.1.2 (Val.zext q.1.1 (srcVal d2 q.2)))) hS4
      (fun hS5 hK => seq_params (vs := a.fn.vregs) _ hS5 hhf hFO2 (frameAv_at hP hok' hd2sp) (fun q hq => ?_) hzip
        fun d h0 h1 h2 h3 h4 h5 h6 _ => hK d ⟨h0, h1, h2, h3, h4, h5, h6⟩)
      fun d3 ⟨hFO3, h1, h2, h3, h4, h5, h6⟩ hS6 => ?_
    · obtain ⟨j, -, hj⟩ := mem_paramSrcs.mp hq
      refine ⟨param_vreg (paramSrcs_mem_params hq), ?_⟩
      obtain ⟨p', src⟩ := q
      cases src with
      | gpr r =>
        have hr := argSrcs_gpr hj
        exact ⟨(argRegs_ne hr).1, (argRegs_ne hr).2.1, fun v hv S hS => allocatable_ne_arg (hV.regs v hv S hS) hr⟩
      | xmm r => exact argSrcs_xmm hj
    have hd3sp : (d3.regs.get64 .rsp).toNat = a.sp := by rw [h2, hd2sp]
    have hhf3 : HomesFit (fctx E a) (d3.regs.get64 .rsp) a.fn.vregs := by rw [h2]; exact hhf
    -- the entry's bytes at and above the frame base are still there
    have habove : ∀ x, a.base ≤ x → byte d3.dmem x = byte s.data.dmem x := by
      intro x hx
      have e4 : byte d3.dmem x = byte d2.dmem x := h4 x fun q hq k' hk' hxin => by
        have := (hhf.spill _ (param_vreg (paramSrcs_mem_params hq)) k' hk').1
        rw [hd2sp] at hxin
        unfold Frame.spillOff Frame.rspOff at hxin; rw [hfS] at hxin this; omega
      have e2 : byte d2.dmem x = byte d1.dmem x := h2b x (fun q hq hxin => by
        have := hsave_lt q hq; omega) fun r hr hxin => by
        have := hvaS r hr
        rw [hd1sp] at hxin
        unfold Frame.rspOff at hxin; rw [hfS] at hxin; omega
      rw [e4, e2, hd1.dmem]
    have hstknd : (((stackParams a.fn.params a.fn.pflt).zipIdx).map (·.1.2)).Nodup := by
      rw [show (fun q : (Bits × Mx.VReg) × Nat => q.1.2) = (fun p : Bits × Mx.VReg => p.2) ∘ Prod.fst from rfl,
        ← List.map_map, List.zipIdx_map_fst]
      exact hnd.sublist ((stackParams_sublist _ _).map _)
    refine seq_stackParams (vs := a.fn.vregs) (fun q => a.regs q.1.2) _ hS6 hhf3 hFO3 (frameAv_at hP hok' hd3sp)
      (fun q hq => ?_) (fun q hq => ?_) hstknd fun d k1 k2 k3 k4 k5 k6 => ?_
    · have hget := zipIdx_get hq
      obtain ⟨hA, bs, hbs, hx⟩ := hstk q.2 q.1 hget
      refine ⟨param_vreg (stackParams_mem (List.mem_of_getElem? hget)), ?_, bs, ?_, hx⟩
      · rw [hd3sp, hfS]; omega
      · rw [hd3sp, hfS, show a.sp + (S + 8 * q.2) = a.base + 8 * q.2 by omega,
          readBytes_congr (m' := byte s.data.dmem) fun i _ => habove _ (by omega)]
        exact hbs
    · have hT := hstkT q.2 q.1 (zipIdx_get hq)
      rw [hd3sp, hfS]
      exact natAv_stack hP (by have := hin.1; omega) (by omega)
    -- the two kinds of parameters are apart (distinct registers)
    have hidx : ∀ q ∈ paramSrcs a.fn.params a.fn.pflt, ∀ q' ∈ (stackParams a.fn.params a.fn.pflt).zipIdx,
        q.1.2 ≠ q'.1.2 := fun q hq q' hq' =>
      paramSrcs_stack_ne hnd hq (List.mem_of_getElem? (zipIdx_get hq'))
    have hsr3 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → r ≠ .rsp →
        (∀ q ∈ a.fn.params, ∀ S, (E.al a.fn).loc q.2 = .reg S → r ≠ S) →
        d.regs.get64 r = s.data.regs.get64 r := by
      intro r hra hrc hr11 hrsp hr
      rw [k3 r hra hrc hr11 (fun q hq => hr q.1 (stack_zipIdx_mem hq)),
        h3 r hra hr11 (fun q hq => hr q.1 (paramSrcs_mem_params hq)), hsr r hr11 hrsp]
    have hbytes : ∀ x, ¬ SaveByte E a x → ¬ VaByte E a x → (∀ q ∈ a.fn.params, ∀ k, (E.al a.fn).loc q.2 = .spill k →
        ¬ (a.sp + (fctx E a).fr.spillOff k ≤ x ∧ x < a.sp + (fctx E a).fr.spillOff k + 8)) →
        byte d.dmem x = byte s.data.dmem x := by
      intro x hxs hxv hxp
      rw [hd3sp] at k4
      rw [hd2sp] at h4
      rw [k4 x (fun q hq => hxp q.1 (stack_zipIdx_mem hq)), h4 x (fun q hq => hxp q.1 (paramSrcs_mem_params hq)),
        h2b x ?_ ?_, hd1.dmem]
      · intro q hq hx
        have := hsv q hq
        unfold Frame.rspOff at hx; rw [hd1sp, hfS] at hx
        exact hxs ⟨q.1, q.2, hq, by omega, by omega⟩
      · intro r hr hx
        have := hvaS r hr
        unfold Frame.rspOff at hx; rw [hd1sp, hfS] at hx
        exact hxv ⟨r, hr, by omega, by omega⟩
    refine seq_jumpToA hSJ ⟨d, ⟨?_, ?_, hsr3, hbytes, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [k1, h1, h2df, hd1.df]
    · rw [k2, hd3sp]
    · intro r hr
      have hA : (d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff r = a.base - r := by
        have := hvaS r hr
        unfold Frame.rspOff; rw [hd1sp, hfS]; omega
      have hv := h2v r hr
      rw [hA] at hv
      refine VaImage.mono (fun i hi => ?_) (VaImage.congr (fun R hR => hd1.regs R (by simpa using (argRegs_ne hR).2.2))
        hd1.zmms hv)
      have := hvaS r hr
      have hxv : VaByte E a (a.base - r + i) := ⟨r, hr, by omega, by omega⟩
      rw [hd3sp] at k4; rw [hd2sp] at h4
      rw [k4 _ fun q hq k' hk' => hxv.not_spill hok' (spill_lt (a := E.al a.fn) (param_vreg (stack_zipIdx_mem hq)) hk'),
        h4 _ fun q hq k' hk' => hxv.not_spill hok' (spill_lt (a := E.al a.fn) (param_vreg (paramSrcs_mem_params hq)) hk')]
    · intro r o hro
      have hl := h2l (r, o) hro
      have hro' := hsv _ hro
      have hA : (d1.regs.get64 .rsp).toNat + (fctx E a).fr.rspOff o = a.base - o := by
        unfold Frame.rspOff; rw [hd1sp, hfS]; simp only at hro'; omega
      rw [hA, hd1.regs r (by simpa using (argRegs_allocatable hro'.2.2).2.2)] at hl
      rw [load64_congr (m' := d2.dmem) (fun i hi => ?_)]
      · exact hl
      · have hsb : SaveByte E a (a.base - o + i) := ⟨r, o, hro, by omega, by omega⟩
        rw [hd3sp] at k4; rw [hd2sp] at h4
        rw [k4 _ fun q hq k' hk' => SaveByte.not_spill hok' hsb
            (spill_lt (a := E.al a.fn) (param_vreg (stack_zipIdx_mem hq)) hk'),
          h4 _ fun q hq k' hk' => SaveByte.not_spill hok' hsb
            (spill_lt (a := E.al a.fn) (param_vreg (paramSrcs_mem_params hq)) hk')]
    · intro q hq
      have := k5 q.1.2 (param_vreg (paramSrcs_mem_params hq)) (fun hm => by
        obtain ⟨q', hq', he⟩ := List.mem_map.mp hm
        exact hidx q hq q' hq' he.symm) _ (h6 q hq)
      have hsv : srcVal d2 q.2 = srcVal s.data q.2 := by
        obtain ⟨j, -, hj⟩ := mem_paramSrcs.mp hq
        obtain ⟨p', src⟩ := q
        cases src with
        | gpr r =>
          have hr := argSrcs_gpr hj
          exact hsr r (argRegs_ne hr).2.1 (argRegs_ne hr).2.2
        | xmm r => exact xlo_of_zkeep hz2 (argSrcs_xmm hj)
      rw [homeVal_iff, k2, h2, hd2sp, hsv] at this
      exact this
    · intro j p hp
      have hq : (p, j) ∈ (stackParams a.fn.params a.fn.pflt).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hp
      have := k6 _ hq
      rw [homeVal_iff, k2, hd3sp] at this
      exact this
  refine ⟨_, (oreach_of_seqJumpA (J := J) hP.good _ _ rfl j s hpl2 hrun2 hpc hw).mono ?_ (Nat.le_refl _)⟩
  rintro t ⟨d, ⟨hdf, hdsp, hdk, hdb, hdv, hdl, hdp, hds⟩, rfl⟩
  have htr : ∀ r, r ≠ .r11 → (d.regs.set64 .r11 (@Kraken.label! E.I.base.exe.labels L).toBitVec).get64 r =
      d.regs.get64 r := fun r hr => get64_set64_other _ hr _
  have htrsp := htr .rsp (by decide)
  -- the parameters' homes are not other homes
  have hnotp : ∀ v ∈ a.fn.vregs, (∀ p : Bits × Mx.VReg, p ∈ a.fn.params → p.2 ≠ v) →
      ∀ q ∈ a.fn.params, q.2 ≠ v := fun v hv hn q hq => hn q hq
  have hbyte : ∀ x, ¬ SaveByte E a x → ¬ VaByte E a x → (∀ q ∈ a.fn.params, ∀ k,
      (E.al a.fn).loc q.2 = .spill k → ¬ (a.sp + (fctx E a).fr.spillOff k ≤ x ∧
        x < a.sp + (fctx E a).fr.spillOff k + 8)) → byte d.dmem x = byte s.data.dmem x := hdb
  have hout : ∀ x, ((a.reserved x = false ∧ ¬ VaByte E a x) ∨ a.base - 8 ≤ x) →
      byte d.dmem x = byte s.data.dmem x := by
    intro x hx
    refine hbyte x (fun hs => ?_) (fun hv => ?_) fun q hq k' hk' hxin => ?_
    · rcases hx with hx | hx
      · rw [hs.reserved hok'] at hx; cases hx.1
      · have := hs.range hok'; omega
    · rcases hx with hx | hx
      · exact hx.2 hv
      · obtain ⟨r, -, -, h2, -⟩ := hv.range hok'; omega
    · have hqv := param_vreg hq
      rcases hx with hx | hx
      · rw [spill_reserved hok' hin hqv hk' hxin.1 hxin.2] at hx; cases hx.1
      · have := (spill_below hok' hqv hk' hxin.1 hxin.2).1; omega
  refine ⟨⟨by rw [hlA], by show (BitVec.toNat _) = _; rw [htrsp, hdsp], fun v hv => ?_, ?_⟩, hdf,
    hMA.mono fun x hx => ?_, ?_⟩
  · show HomeIn (fctx E a) _ d.dmem a.sp v (a.regs v)
    by_cases hvp : ∃ p ∈ a.fn.params, p.2 = v
    · obtain ⟨p, hp, rfl⟩ := hvp
      obtain ⟨j', hj1'⟩ := List.mem_iff_getElem?.mp hp
      obtain ⟨b', hb'⟩ : ∃ b', a.fn.pflt[j']? = some b' := by
        have := (List.getElem?_eq_some_iff.mp hj1').1
        exact ⟨a.fn.pflt[j']'(by omega), List.getElem?_eq_getElem _⟩
      rcases argSrcs_split hfit6 hb' with ⟨src, hsrc⟩ | ⟨rfl, h6, -⟩
      · have hq : (p, src) ∈ paramSrcs a.fn.params a.fn.pflt := mem_paramSrcs.mpr ⟨j', hj1', hsrc⟩
        rw [hpar (p, src) hq]
        exact homeIn_congr (fun S hS => htr S (argRegs_allocatable (hV.regs _ hv S hS)).2.1)
          (fun _ _ _ _ => rfl) (hdp _ hq)
      · have hp' : (stackParams a.fn.params a.fn.pflt)[(a.fn.pflt.take j').count false -
            Backend.X64.argRegs.length]? = some p := stackParams_getElem?.mpr ⟨j', hj1', hb', by omega⟩
        exact homeIn_congr (fun S hS => htr S (argRegs_allocatable (hV.regs _ hv S hS)).2.1)
          (fun _ _ _ _ => rfl) (hds _ p hp')
    · have hn : ∀ p : Bits × Mx.VReg, p ∈ a.fn.params → p.2 ≠ v := fun p hp e => hvp ⟨p, hp, e⟩
      refine homeIn_congr (fun S hS => ?_) (fun k' hk' i hi => ?_) (hhom v hv hn)
      · have hSa := argRegs_allocatable (hV.regs _ hv S hS)
        rw [htr S hSa.2.1, hdk S hSa.1 (allocatable_ne_rcx (hV.regs _ hv S hS)) hSa.2.1 hSa.2.2
          fun q hq S' hS' e => ?_]
        subst e
        exact hnotp v hv hn q hq (hV.inj _ (param_vreg hq) v hv (hS'.trans hS.symm))
      · refine hbyte _ (fun hs => SaveByte.not_spill hok' hs (spill_lt (a := E.al a.fn) hv hk') ⟨by omega, by omega⟩)
          (fun hva => hva.not_spill hok' (spill_lt (a := E.al a.fn) hv hk') ⟨by omega, by omega⟩)
          fun q hq k'' hk'' hxin => ?_
        have hqv := param_vreg hq
        have := slot_apart hV hqv hv (hnotp v hv hn q hq) hk'' hk'
        omega
  · refine hrest.congr hP.valid (fun y hy => hout y (.inr hy)) fun r hr => ?_
    unfold callerView
    cases hlk : (fctx E a).fr.saves.lookup r with
    | some o =>
      simp only []
      rw [hdl r o (saves_lookup_mem hlk)]; rfl
    | none =>
      simp only []
      have hra := argRegs_allocatable hr
      rw [htr r hra.2.1, hdk r hra.1 (allocatable_ne_rcx hr) hra.2.1 hra.2.2 fun q hq S hS e => ?_]
      subst e
      exact saved_of_home hP.valid hok' (param_vreg hq) hS hlk
  · rw [← hMA x hx]
    exact hout x (.inl (hRa x hx))
  · exact hdv

/-! ## The result's store after a call or the access of a volatile load or an atomic access (`ContAcc`) -/

theorem callRet_allI (c : FCtx) (fl : Bool) (ret : Option (Bits × Mx.VReg)) : AllI (callRet c fl ret) :=
  allI_callRet c fl ret

theorem ret_vreg {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : f.block l = some b) {k : Nat}
    {i : Mx.Instr} (hi : b.body[k]? = some i) {w : Bits} {fl : Bool} {r : Mx.VReg}
    (hc : (∃ g args, i = .call g args (some (w, fl, r))) ∨ (∃ g args, i = .callInd g args (some (w, fl, r))) ∨
      ContAcc w r i) :
    r ∈ f.vregs := by
  refine vregs_of_block hb (List.mem_of_getElem? hi) ?_
  rcases hc with ⟨g, args, rfl⟩ | ⟨g, args, rfl⟩ | hc
  · simp [Mx.Instr.vregs]
  · simp [Mx.Instr.vregs]
  · cases i <;> simp only [ContAcc] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;> simp [Mx.Instr.vregs]

/-- **The result's store runs to the next body position** (`ContAt` to
`BodyAt`): memory changes only on the result's spill slot, which is
reserved. -/
theorem cont_reach {E : ECtx} (hP : Placed E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame}
    {m : Mx.FMem} {R : Nat → Bool} {l : IR.Label} {k : Nat}
    (hRa : ∀ x, R x = false → a.reserved x = false)
    (hMA : MemAgree E h R s.data.dmem m) (hsh : MemShape E.I s.data.dmem)
    (hcont : ContAt E s a l k stk ctl) :
    ∃ n, OReachIn E.I E.X.volRanges ctl h (fun t => BodyAt E t a l k stk ctl ∧ t.data.df = s.data.df ∧
      MemAgree E h R t.data.dmem m) n s := by
  obtain ⟨k', ret, is, t, rfl, hsite, hpc0, hsp, hretv, hhom, hrest⟩ := hcont
  obtain ⟨bb, hbb, his, htt, hcall⟩ : ∃ bb, a.fn.block l = some bb ∧ is = bb.body.drop (k' + 1) ∧ t = bb.term ∧
      ((∃ f args, bb.body[k']? = some (.call f args ret)) ∨ (∃ g args, bb.body[k']? = some (.callInd g args ret)) ∨
        ∃ w d i, ret = some (w, false, some d) ∧ bb.body[k']? = some i ∧ ContAcc w d i) := by
    rcases hsite with ⟨bb, hbb, his, htt, hc | hc⟩ | ⟨bb, hbb, his, htt, hc⟩
    · exact ⟨bb, hbb, his, htt, .inl hc⟩
    · exact ⟨bb, hbb, his, htt, .inr (.inl hc)⟩
    · exact ⟨bb, hbb, his, htt, .inr (.inr hc)⟩
  have hok := hrest.frameOK
  have hin := hok.frameIn
  have hspS := hok.sp
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  obtain ⟨i, hi, hci⟩ : ∃ i, bb.body[k']? = some i ∧
      ((∃ g args, i = .call g args ret) ∨ (∃ g args, i = .callInd g args ret) ∨
        ∃ w d, ret = some (w, false, some d) ∧ ContAcc w d i) := by
    rcases hcall with ⟨g, args, h'⟩ | ⟨g, args, h'⟩ | ⟨w, d, i, hr, h', hc⟩
    · exact ⟨_, h', .inl ⟨g, args, rfl⟩⟩
    · exact ⟨_, h', .inr (.inl ⟨g, args, rfl⟩)⟩
    · exact ⟨_, h', .inr (.inr ⟨w, d, hr, hc⟩)⟩
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hfr]; rfl
  have hspS : a.sp + (fctx E a).fr.size = a.base := by
    show a.sp + (Frame.ofFunc a.fn (E.al a.fn)).size = a.base
    rw [hspS]; have := hin.2.1; omega
  have hbase : a.base ≤ 2 ^ 64 := Nat.le_trans hin.2.2.1 hin.2.2.2
  -- the code after the call
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hbb henv k'
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcf : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hdrop : bb.body.drop k' = i :: bb.body.drop (k' + 1) := by
    rw [List.drop_eq_getElem_cons (by
      rcases Nat.lt_or_ge k' bb.body.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hi; cases hi)]
    rw [List.getElem?_eq_some_iff.mp hi |>.2]
  have hinstr : c.instrAt l k' i =
      callPre c l k' i ++ callRet c.toFCtx (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) := by
    rcases hci with ⟨g, args, rfl⟩ | ⟨g, args, rfl⟩ | ⟨w, d, rfl, hc⟩
    · exact instr_call c l k' g args ret
    · exact instr_callInd c l k' g args ret
    · cases i <;> simp only [ContAcc] at hc <;> obtain ⟨rfl, rfl⟩ := hc
      · exact instrAt_vload c l k' _ _ _
      · exact instrAt_aload c l k' _ _ _
      · exact instrAt_axchg c l k' _ _ _ _
      · exact instrAt_axadd c l k' _ _ _ _ _
  rw [hdrop, bodyFrom_cons, hinstr, hcf] at hpl hrun
  rw [show (callPre c l k' i ++ callRet (fctx E a) (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) ++
      c.bodyFrom l (k' + 1) (bb.body.drop (k' + 1))) ++
      (c.term (2 * (blocksBefore l a.fn.blocks).length) bb.term).1 ++ post =
      callPre c l k' i ++ (callRet (fctx E a) (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) ++
        (c.bodyFrom l (k' + 1) (bb.body.drop (k' + 1)) ++
      (c.term (2 * (blocksBefore l a.fn.blocks).length) bb.term).1 ++ post)) by simp only [List.append_assoc],
    sized_append] at hpl hrun
  have hpl2 := hpl.append.2
  have hrun2 := hrun.append.2
  rw [sized_append] at hpl2 hrun2
  have hplX := hpl2.append.1
  have hrunX := hrun2.append.1
  generalize hjc : E.pl.body a.unit (fidx E a) l k' + (sized (callPre c l k' i)).length = jc at hplX hrunX
  have hcont : E.pl.cont a.unit (fidx E a) l k' = jc := by
    rw [hP.cont _ _ _ _ _ _ _ _ hu hf hbb hi, ← hjc, sized_length, hcdef]
  have hpc : s.pc = E.I.base.exe.addrOf jc := by
    apply Int64.toBitVec_inj.mp; rw [hpc0]; unfold contAddr; rw [hcont]; rfl
  have hnext : E.pl.body a.unit (fidx E a) l (k' + 1) =
      jc + (sized (callRet (fctx E a) (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret))).length := by
    have hb1 := hP.body _ _ _ _ _ _ (k' + 1) hu hf hbb
    have hb0 := hP.body _ _ _ _ _ _ k' hu hf hbb
    have : (sctxOf (E.opts a.unit) (E.fns a.unit) (fidx E a) a.fn (E.al a.fn)).instrAt l k' i = c.instrAt l k' i := by
      rw [← hcdef]; rfl
    rw [hb1, instrOff_succ _ _ _ _ _ _ _ hi, ← hjc, hb0, sized_length, sized_length, this, hinstr, hcf,
      List.length_append]; omega
  cases hrr : Mx.Instr.retReg ret with
  | none =>
    refine ⟨0, .done ⟨⟨?_, hsp, fun v hv => hhom v hv (fun p hp => by rw [hrr] at hp; cases hp), hrest⟩, rfl, hMA⟩⟩
    rw [hpc, hnext, hrr]; rfl
  | some p =>
    obtain ⟨w, r⟩ := p
    obtain ⟨fl, rfl⟩ : ∃ fl, ret = some (w, fl, some r) := by
      rcases ret with _ | ⟨w', fl', _ | r'⟩ <;> simp [Mx.Instr.retReg] at hrr
      obtain ⟨rfl, rfl⟩ := hrr; exact ⟨fl', rfl⟩
    rw [hrr, show Mx.Instr.retFlt (some (w, fl, some r)) = fl from rfl] at hnext hplX hrunX
    have hr : r ∈ a.fn.vregs := ret_vreg hbb hi (hci.imp id (Or.imp id fun ⟨w', d, he, hx⟩ => by
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact hx))
    have hfit : HomesFit (fctx E a) (s.data.regs.get64 .rsp) a.fn.vregs := by
      refine homesFit_of_valid (hP.valid.of hrest.frameOK) ?_
      rw [hsp]; have : (fctx E a).fr.size = (Frame.ofFunc a.fn (E.al a.fn)).size := rfl; omega
    have hall := callRet_allI (fctx E a) fl (some (w, r))
    have hS := spans_of_allI hP.good hall hplX hrunX
    have hhw : HomeWritable (fctx E a) E.I.base s.data r := by
      intro j hj
      have hsf := slot_size hr hj
      rw [hsp]
      refine ⟨readBytes_isSome fun i hi => hsh.2.1 _ (by have := hin.1; omega) (by have := hin.2.2.1; omega),
        fun x h1 h2 => hP.stackRW x (by have := hin.1; omega) (by have := hin.2.2.1; omega)⟩
    have hw : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges)
        (fun e => InstrPost (fctx E a) s.data e r (Val.zext w (retVal fl s.data)))
        (E.I.base.exe.addrOf jc) (sized (callRet (fctx E a) fl (some (w, r)))) s.data := by
      refine seq_then_stVA hS (fun {Q'} hS1 hK => ?_) hhw (homeAv_at hP hrest.frameOK hin hsp hr) fun e he => he
      cases fl
      · simp only [Bool.false_eq_true, ite_false, List.nil_append] at hS1 ⊢
        exact seq_zextA hS1 fun d hd hdv => hK d (hd.widen (by simp [scratchRegs])) hdv
      · simp only [ite_true, List.singleton_append] at hS1 ⊢
        refine seq_thenA (a := [fromX .rax (.xmm .mm0)])
          (P := fun d => d = { s.data with regs := s.data.regs.set64 .rax (xlo s.data .mm0) }) hS1
          (fun hS0 hK0 => SeqWp.toA_noAcc (NoAccCode.cons (by noacc) trivial)
            (seq_fromX (rest := []) hS0 fun _ => SeqWp.nil (hK0 _ rfl))) fun d0 hd0 hS2 => ?_
        subst hd0
        refine seq_zextA hS2 fun d hd hdv => hK d ?_ ?_
        · have h1 : RegEffect s.data { s.data with regs := s.data.regs.set64 .rax (xlo s.data .mm0) } [.rax] :=
            ⟨fun r hr' => get64_set64_other _ (by simpa using hr') _, rfl, rfl, fun _ _ => rfl⟩
          exact (h1.comp hd (fun _ h => h) (fun _ h => h)).widen (by simp [scratchRegs])
        · rw [hdv]; simp [retVal]
    refine ⟨_, (oreach_of_seqWpA (ctl := ctl) (h := h) hP.good _ jc s hplX hrunX hpc hw).mono ?_ (Nat.le_refl _)⟩
    rintro t ⟨htpc, hpost⟩
    have hX : a.regs r = Val.zext w (retVal fl s.data) := hretv w r rfl
    have hrsp : t.data.regs.get64 .rsp = s.data.regs.get64 .rsp := hpost.rsp hfit.safe hr
    have hout : ∀ x, (∀ j, (E.al a.fn).loc r = .spill j →
        ¬ (a.sp + (fctx E a).fr.spillOff j ≤ x ∧ x < a.sp + (fctx E a).fr.spillOff j + 8)) →
        byte t.data.dmem x = byte s.data.dmem x := by
      intro x hx
      refine hpost.byte_out hfit hr x fun j hj => ?_
      rw [hsp]; exact hx j hj
    have hsp' : (t.data.regs.get64 .rsp).toNat = a.sp := by rw [hrsp, hsp]
    have hok' := hrest.frameOK
    refine ⟨⟨?_, hsp', fun v hv => ?_, ?_⟩, hpost.df, hMA.mono fun x hx => ?_⟩
    · rw [htpc, hnext]; rfl
    · show HomeIn (fctx E a) t.data.regs.get64 t.data.dmem a.sp v (a.regs v)
      by_cases hvd : v = r
      · subst hvd
        have := hpost.homeVal hfit hv
        rw [homeVal_iff, hsp', ← hX] at this
        exact this
      · have hy : HomeVal (fctx E a) s.data v (a.regs v) := by
          rw [homeVal_iff, hsp]
          exact hhom v hv fun p hp => by cases hp; exact fun e => hvd e.symm
        have := hpost.homeVal_other hfit hr hv hvd hy
        rw [homeVal_iff, hsp'] at this
        exact this
    · refine hrest.step hP.valid (fun y hy => hout y fun j hj hys => ?_)
        (fun y hy => hout y fun j hj hys => (spill_below hok' hr hj hys.1 hys.2).2 hy) (fun r' hr' hn => ?_)
      · have := (spill_below hok' hr hj hys.1 hys.2).1; have hy' : a.base - 8 ≤ y := hy; omega
      · exact hpost.regs_keep r' (not_mem_scratchRegs_of_allocatable hr')
          (fun S hS e' => saved_of_home hP.valid hok' hr hS (e' ▸ hn))
    · rw [← hMA x hx, hout x]
      intro j hj hxs
      have := spill_reserved hok' hin hr hj hxs.1 hxs.2
      rw [hRa x hx] at this; exact Bool.false_ne_true this

/-! ## `EntryCont` -/

section EvRun

variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap} {σ : Type}
  {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop} {s₀ : σ}

/-- **A run to states that are `EvI` of the same source state is `EvI`**,
with an invariant `Inv` of the open process's states kept by its steps. -/
theorem evI_of_oreach {R : List (Nat × Nat)} (hq : ∀ {l}, QuietIn R l → LblBy EM l []) {Inv : Open.OState → Prop}
    (hInv : ∀ t l t', Inv t → Open.Step I t l t' → Inv t')
    {Q : MachineState → Prop} (hQ : ∀ t, Q t → Inv (.run t ctl h) → EvI EM (Open.lts I) S M s₀ (.run t ctl h)) :
    ∀ {n : Nat} {t : MachineState}, OReachIn I R ctl h Q n t → Inv (.run t ctl h) →
      EvI EM (Open.lts I) S M s₀ (.run t ctl h)
  | _, _, .done hq', hi => hQ _ hq' hi
  | _, t, .step h₁ h₂ h₃, hi => by
    refine EvI.mk (fun hf => by simp [Open.lts] at hf) (fun _ => .inl ?_) fun l t' hs => ?_
    · obtain ⟨l, t', ht'⟩ := h₃; exact ⟨l, t', ht'⟩
    · obtain ⟨hl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨hq hl, .inl trivial⟩
      · exact .inr ⟨hq hl, .inr (evI_of_oreach hq hInv hQ (h₂ l s' hs) (hInv _ _ _ hi hs))⟩

end EvRun

/-- A source state whose match is after a call in (`EntryAt`), or after
a call or a volatile load's access (`ContAt`), simulates: the code there
(the prologue, the result's store) runs to the body position. -/
def EntryCont (E : ECtx) : Prop :=
  ∀ s ctl h a code term stk m l b k, a.fn.block l = some b → term = b.term → code = b.body.drop k →
    k ≤ b.body.length → HeapOK E a stk h → s.data.df = false →
    MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m →
    OInv E.I (.run s ctl h) → (EntryAt E s a l k stk ctl ∨ ContAt E s a l k stk ctl) →
    SimAtI E (.run s ctl h) (.run a code term stk m)

theorem EntryCont.term {E : ECtx} (h : EntryCont E) (t : Mx.Term) : EntryContSim E t :=
  fun s ctl hp a stk m l b k hb ht hd hk hhp hdf hMA hi hpos =>
    h s ctl hp a [] t stk m l b k hb ht.symm hd.symm hk hhp hdf hMA hi hpos

/-- The simulation of a matched pair at a body position (`BodyAt`): the
obligations' body-position cases together. -/
def BodySim (E : ECtx) : Prop :=
  ∀ s ctl h a code term stk m l b k, a.fn.block l = some b → code = b.body.drop k → term = b.term →
    k ≤ b.body.length → HeapOK E a stk h → s.data.df = false →
    MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m →
    OInv E.I (.run s ctl h) → BodyAt E s a l k stk ctl → SimAtI E (.run s ctl h) (.run a code term stk m)

/-- **`EntryCont` from the body positions' simulation**: the prologue
(`entry_reach`) and the result's store (`cont_reach`) run to a body
position of the same source state. -/
theorem entryCont_of_body {E : ECtx} (hP : Placed E) (hI : TermInv E) (hPF : ParamsFit E)
    (hSh : ShapeStep E.I) (hB : BodySim E) : EntryCont E := by
  intro s ctl h a code term stk m l b k hb hterm hcode hk hhp hdf hMA hi hpos
  by_cases hsb : SilentBad E.src (.run a code term stk m)
  · exact .inl hsb
  refine .inr ?_
  have hRa : ∀ x, Mx.accReserved E.FL a stk x = false → a.reserved x = false := fun x hx => hhp.res_false hx
  have hsh : MemShape E.I s.data.dmem := hi.1
  have key : ∀ t, (BodyAt E t a l k stk ctl ∧ t.data.df = s.data.df ∧
      MemAgree E h (Mx.accReserved E.FL a stk) t.data.dmem m) →
      OInv E.I (.run t ctl h) → EvI E.EM E.tgt E.src (Match E) (.run a code term stk m) (.run t ctl h) := by
    rintro t ⟨hbody, htdf, htMA⟩ hti
    rcases hB t ctl h a code term stk m l b k hb hcode hterm hk hhp (htdf.trans hdf) htMA hti hbody with h' | h'
    · exact absurd h' hsb
    · exact h'
  rcases hpos with hent | hcont
  · obtain ⟨⟨hk0, hl, -⟩, hva⟩ := id hent
    subst hk0; subst hl
    obtain ⟨n, hr⟩ := entry_reach hP hI hPF (fun x hx => ⟨hRa x hx, vaByte_none hva x⟩) hMA hsh hb hent.1
    exact evI_of_oreach (fun h => ECtx.quiet h) (fun t l t' => hSh t l t') key
      (hr.mono (fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1⟩) (Nat.le_refl _)) hi
  · obtain ⟨n, hr⟩ := cont_reach hP hRa hMA hsh hcont
    exact evI_of_oreach (fun h => ECtx.quiet h) (fun t l t' => hSh t l t') key hr hi

end VerifiedCC.Proof.Emit
