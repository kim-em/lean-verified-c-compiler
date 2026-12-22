/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv

/-!
# The register save area spill

A variadic function's prologue spills its six INTEGER argument registers
and `%xmm0`-`%xmm7` to its register save area (`vaSpill`, varargs-defs
1a-ii): `stRsp` stores for the first, `movaps` stores (`stRspX`, 16-byte
aligned) for the second.

* `wpA_movapsSt`, `seq_stRspXA`: one `movaps` store through `rsp`.
* `seq_gspills`, `seq_xspills`: the two lists of stores.
* `seq_vaSpill`: the whole spill, with the bytes it leaves (`VaImage`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Bytes of a 128-bit store -/

theorem toBytes_add : ∀ (n m : Nat) (x : Int),
    Int.toBytes (n + m) x = Int.toBytes n x ++ Int.toBytes m (x / 256 ^ n)
  | 0, m, x => by simp [Int.toBytes]
  | n + 1, m, x => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [Int.toBytes, List.cons_append]
    rw [toBytes_add n m (x / 256), Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ', Int.mul_comm]

/-- The low eight bytes a 128-bit store writes are the bytes of the low 64
bits. -/
theorem toBytes16_lo (v : BitVec 128) :
    ((Int.toBytes 16 v.toInt).map (·.toBitVec)).take 8 = bytesOf (v.setWidth 64) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, toBytes_add, List.map_append, List.take_left' (by simp [Int.toBytes_length])]
  rw [← toBytes8, ← Int.toBytes_emod 8 v.toInt, ← Int.toBytes_emod 8 (v.setWidth 64).toInt]
  congr 2
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  have := v.isLt
  split <;> split <;> omega

/-! ## One `movaps` store -/

section Store
variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

/-- `movaps [a], x` at a 16-byte aligned address `A`. -/
theorem wpA_movapsSt [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData}
    {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    {x : RegMm} {a : AddrExpr} {A : BitVec 64} {old : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hal : A.toNat % 16 = 0) (hr : readBytes (byte s.dmem) A.toNat 16 = some old)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + 16 → ¬ I.ReadOnlyAt y) (hS : Av (.write (accSpan A 16)))
    (hn : WpA I s.dmem Av F Q
      (next { s with dmem := Mem.storeInt s.dmem A 16 (s.zmms.get (AvxReg.xmm x)).toInt })) :
    WpA I s.dmem Av F Q (Directive.interp (isse (.movaps (.mem a) (.avx (.xmm x)))) s p next jmp) := by
  simp only [isse, Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, MachineData.storeAvx]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  have hal' : isAligned AvxWidth.W128.bytes A = true := by
    simp only [isAligned, AvxWidth.bytes, beq_iff_eq]; exact hal
  simp only [hal', Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  refine wpA_write _ _ ?_ ?_ ?_ ?_
  · show (readBytes (byte s.dmem) A.toNat 16).isSome; rw [hr]; rfl
  · exact hW
  · exact hS
  · simp only [AvxWidth.bytes]
    rw [loadInt_some' hr]; exact hn

/-- `[rsp + n] := x` (128 bits, `movaps`; the large form sets `r11` to `n`). -/
theorem seq_stRspXA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {x : RegMm}
    {n : Nat} {old : List (BitVec 8)} (hS : Spans I pc (sized (stRspX n x)))
    (hal : ((s.regs.get64 .rsp).toNat + n) % 16 = 0)
    (hr : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + n) 16 = some old)
    (hW : ∀ y, (s.regs.get64 .rsp).toNat + n ≤ y → y < (s.regs.get64 .rsp).toNat + n + 16 → ¬ I.ReadOnlyAt y)
    (hav : NatAv Av ((s.regs.get64 .rsp).toNat + n) 16)
    (hQ : ∀ r, (r = s.regs ∨ r = s.regs.set64 .r11 (BitVec.ofNat 64 n)) →
      Q { s with regs := r,
                 dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + n)) 16
                   (s.zmms.get (AvxReg.xmm x)).toInt }) :
    SeqWpA I F Av Q pc (sized (stRspX n x)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hlt := readBytes_lt hr (by decide)
  have hA : ((s.regs.get64 .rsp) + BitVec.ofNat 64 n).toNat = (s.regs.get64 .rsp).toNat + n :=
    bv_add_ofNat_toNat _ _ (by omega)
  have hAe : (s.regs.get64 .rsp) + BitVec.ofNat 64 n = BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + n) := by
    apply BitVec.eq_of_toNat_eq; rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)]
  unfold stRspX at hS ⊢
  split
  · rename_i hf
    simp only [hf, ite_true] at hS
    refine SeqWpA.one (wpA_movapsSt (old := old) hS.head (eaddr_atReg _ _ _ _) ?_ ?_ ?_ ?_ ⟨⟨rfl, ?_⟩, trivial⟩)
    · rw [ofInt_natCast64, hA]; exact hal
    · rw [ofInt_natCast64, hA]; exact hr
    · rw [ofInt_natCast64, hA]; exact hW
    · rw [ofInt_natCast64]; exact hav.write hA hlt
    · refine SeqWpA.nil ?_
      rw [ofInt_natCast64, hAe]; simpa using hQ _ (Or.inl rfl)
  · rename_i hf
    simp only [hf, ite_false, Bool.false_eq_true] at hS
    simp only [storeScratch] at hS ⊢
    refine SeqWpA.ldImm_append hS fun _ hS' => ?_
    have hrsp : (s.regs.set64 .r11 (BitVec.ofNat 64 n)).get64 .rsp = s.regs.get64 .rsp :=
      get64_set64_other _ (by decide) _
    have h11 : (s.regs.set64 .r11 (BitVec.ofNat 64 n)).get64 .r11 = BitVec.ofNat 64 n :=
      get64_set64_same _ _ _
    refine SeqWpA.one (wpA_movapsSt (old := old) hS'.head (eaddr_atRegIdx _ _ _ _) ?_ ?_ ?_ ?_ ⟨⟨rfl, ?_⟩, trivial⟩)
    · simp only [hrsp, h11, hA]; exact hal
    · simp only [hrsp, h11, hA]; exact hr
    · simp only [hrsp, h11, hA]; exact hW
    · simp only [hrsp, h11]; exact hav.write hA hlt
    · refine SeqWpA.nil ?_
      simp only [hrsp, h11, hAe]; simpa using hQ _ (Or.inr rfl)

theorem byte_storeInt16 (m : DataMem) {A : Nat} (x : BitVec 128) (hA : A + 16 ≤ 2 ^ 64) (a : Nat) :
    byte (Mem.storeInt m (BitVec.ofNat 64 A) 16 x.toInt) a =
      if A ≤ a ∧ a < A + 16 then ((Int.toBytes 16 x.toInt)[a - A]?).map (·.toBitVec) else byte m a :=
  byte_storeInt m A 16 _ hA a

theorem byte_storeInt16_lo (m : DataMem) {A : Nat} (x : BitVec 128) (hA : A + 16 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) :
    byte (Mem.storeInt m (BitVec.ofNat 64 A) 16 x.toInt) (A + i) = (bytesOf (x.setWidth 64))[i]? := by
  rw [byte_storeInt16 _ _ hA, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← toBytes16_lo,
    List.getElem?_take_of_lt hi, List.getElem?_map, show A + i - A = i by omega]

theorem byte_storeInt16_out (m : DataMem) {A : Nat} (x : BitVec 128) (hA : A + 16 ≤ 2 ^ 64) {a : Nat}
    (ha : a < A ∨ A + 16 ≤ a) : byte (Mem.storeInt m (BitVec.ofNat 64 A) 16 x.toInt) a = byte m a := by
  rw [byte_storeInt16 _ _ hA, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem byte_storeInt16_isSome (m : DataMem) {A : Nat} (x : BitVec 128) (hA : A + 16 ≤ 2 ^ 64) {a : Nat}
    (h : (byte m a).isSome) : (byte (Mem.storeInt m (BitVec.ofNat 64 A) 16 x.toInt) a).isSome := by
  rw [byte_storeInt16 _ _ hA]
  split
  · rename_i hin
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]; rfl
  · exact h

theorem xmm_lo (z : RegZmms) (r : RegMm) : (z.get (AvxReg.xmm r)).setWidth 64 = (z.get512 r).setWidth 64 := by
  show ((z.get512 r).extractLsb' 0 128).setWidth 64 = _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have : i < 128 := by omega
  simp [this]

/-- The eight bytes at `A` are `v`'s. -/
def Bytes8At (m : DataMem) (A : Nat) (v : BitVec 64) : Prop := ∀ i < 8, byte m (A + i) = (bytesOf v)[i]?

theorem FrameOk.slot16 {s : MachineData} {fr : Frame} (h : FrameOk I s fr) {off : Nat} (ho : off + 16 ≤ fr.size) :
    (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + off) 16).isSome ∧
    ∀ a, (s.regs.get64 .rsp).toNat + off ≤ a → a < (s.regs.get64 .rsp).toNat + off + 16 → ¬ I.ReadOnlyAt a :=
  ⟨readBytes_isSome fun i hi => (h.2 _ (by omega) (by omega)).1, fun a h1 h2 => (h.2 a (by omega) (by omega)).2⟩

/-- **The INTEGER spills**: register `R` of each `(R, i)` to
`[rsp + B + 8 i]`; the registers but `r11` and the other bytes are
kept. -/
theorem seq_gspills (fr : Frame) (B : Nat) :
    ∀ (l : List (Reg64 × Nat)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (l.flatMap fun (R, i) => stRsp (B + 8 * i) R)) →
    (∀ q ∈ l, q.1 ≠ .r11) → FrameOk I s fr → FrameAv Av s fr → (∀ q ∈ l, B + 8 * q.2 + 8 ≤ fr.size) →
    (l.map (·.2)).Nodup →
    (∀ d, FrameOk I d fr → d.df = s.df → RegsKeep s d [.r11] →
      (∀ x, (∀ q ∈ l, ¬ ((s.regs.get64 .rsp).toNat + B + 8 * q.2 ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + B + 8 * q.2 + 8)) → byte d.dmem x = byte s.dmem x) →
      (∀ q ∈ l, Bytes8At d.dmem ((s.regs.get64 .rsp).toNat + B + 8 * q.2) (s.regs.get64 q.1)) →
      d.zmms = s.zmms → Q d) →
    SeqWpA I F Av Q pc (sized (l.flatMap fun (R, i) => stRsp (B + 8 * i) R)) s
  | [], Q, pc, s, _, _, hfr, _, _, _, hQ => SeqWpA.nil (hQ s hfr rfl (RegsKeep.refl _ _) (fun _ _ => rfl) (by simp) rfl)
  | (r, o) :: sv, Q, pc, s, hS, hr, hfr, hFA, hoff, hnd, hQ => by
    simp only [List.flatMap_cons] at hS ⊢
    have hr0 : r ≠ .r11 := hr (r, o) (by simp)
    have ho0 : B + 8 * o + 8 ≤ fr.size := hoff (r, o) (by simp)
    have hA : (s.regs.get64 .rsp).toNat + (B + 8 * o) + 8 ≤ 2 ^ 64 := by have := hfr.1; omega
    obtain ⟨hm, hW⟩ := hfr.slot ho0
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm
    refine seq_thenA (P := fun e => RegsKeep s e [.r11] ∧ e.df = s.df ∧
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + (B + 8 * o))) 8
        (s.regs.get64 r).toInt ∧ e.zmms = s.zmms) hS
      (fun hS1 hK => seq_stRspA hS1 hr0 hold hW (hFA.at ho0) fun rg hrg => hK _ ⟨by
        rcases hrg with rfl | rfl
        · exact RegsKeep.refl _ _
        · intro r' hr'; exact get64_set64_other _ (by simpa using hr') _, rfl, rfl, rfl⟩)
      fun e ⟨hek, hedf, hem, hez⟩ hS2 => ?_
    have hersp : e.regs.get64 .rsp = s.regs.get64 .rsp := hek .rsp (by simp)
    have hfr' : FrameOk I e fr := hfr.keep hersp fun a ha => by rw [hem]; exact byte_storeInt8_isSome _ _ hA ha
    have hnd' := List.nodup_cons.mp (by simpa using hnd : (o :: sv.map (·.2)).Nodup)
    refine seq_gspills fr B sv hS2 (fun q hq => hr q (by simp [hq])) hfr' (hFA.keep hersp)
      (fun q hq => hoff q (by simp [hq])) hnd'.2
      fun d hdfr hddf hdk hdb hdl hdz => hQ d hdfr (by rw [hddf, hedf]) (hek.trans hdk) (fun x hx => ?_) ?_
        (hdz.trans hez)
    · rw [hersp] at hdb
      rw [hdb x (fun q hq => hx q (by simp [hq])), hem]
      exact byte_storeInt8_out _ _ hA (by have := hx (r, o) (by simp); simp only at this; omega)
    · intro q hq
      rw [hersp] at hdl hdb
      rcases List.mem_cons.mp hq with rfl | hq
      · intro i hi
        rw [hdb _ (fun q' hq' => by
          have hne : q'.2 ≠ o := fun e => hnd'.1 (e ▸ List.mem_map_of_mem hq')
          omega), hem, show (s.regs.get64 .rsp).toNat + B + 8 * o + i =
            (s.regs.get64 .rsp).toNat + (B + 8 * o) + i by omega, byte_storeInt8 _ _ _ hA,
          ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show (s.regs.get64 .rsp).toNat + (B + 8 * o) + i -
            ((s.regs.get64 .rsp).toNat + (B + 8 * o)) = i by omega]
      · intro i hi
        rw [hdl q hq i hi, hek q.1 (by simp [hr q (by simp [hq])])]

/-- **The vector spills**: the low 128 bits of `%xmm`x of each `(x, j)`
to `[rsp + B + 16 j]` (`movaps`, 16-byte aligned); the registers but
`r11` and the other bytes are kept. -/
theorem seq_xspills (fr : Frame) (B : Nat) :
    ∀ (l : List (RegMm × Nat)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (l.flatMap fun (x, j) => stRspX (B + 16 * j) x)) →
    FrameOk I s fr → FrameAv Av s fr → (∀ q ∈ l, B + 16 * q.2 + 16 ≤ fr.size) →
    ((s.regs.get64 .rsp).toNat + B) % 16 = 0 → (l.map (·.2)).Nodup →
    (∀ d, FrameOk I d fr → d.df = s.df → RegsKeep s d [.r11] →
      (∀ x, (∀ q ∈ l, ¬ ((s.regs.get64 .rsp).toNat + B + 16 * q.2 ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + B + 16 * q.2 + 16)) → byte d.dmem x = byte s.dmem x) →
      (∀ q ∈ l, Bytes8At d.dmem ((s.regs.get64 .rsp).toNat + B + 16 * q.2) (xlo s q.1)) →
      d.zmms = s.zmms → Q d) →
    SeqWpA I F Av Q pc (sized (l.flatMap fun (x, j) => stRspX (B + 16 * j) x)) s
  | [], Q, pc, s, _, hfr, _, _, _, _, hQ => SeqWpA.nil (hQ s hfr rfl (RegsKeep.refl _ _) (fun _ _ => rfl) (by simp) rfl)
  | (r, o) :: sv, Q, pc, s, hS, hfr, hFA, hoff, hal, hnd, hQ => by
    simp only [List.flatMap_cons] at hS ⊢
    have ho0 : B + 16 * o + 16 ≤ fr.size := hoff (r, o) (by simp)
    have hA : (s.regs.get64 .rsp).toNat + (B + 16 * o) + 16 ≤ 2 ^ 64 := by have := hfr.1; omega
    obtain ⟨hm, hW⟩ := hfr.slot16 ho0
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm
    refine seq_thenA (P := fun e => RegsKeep s e [.r11] ∧ e.df = s.df ∧
      e.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + (B + 16 * o))) 16
        (s.zmms.get (AvxReg.xmm r)).toInt ∧ e.zmms = s.zmms) hS
      (fun hS1 hK => seq_stRspXA hS1 (by omega) hold hW (hFA.at ho0) fun rg hrg => hK _ ⟨by
        rcases hrg with rfl | rfl
        · exact RegsKeep.refl _ _
        · intro r' hr'; exact get64_set64_other _ (by simpa using hr') _, rfl, rfl, rfl⟩)
      fun e ⟨hek, hedf, hem, hez⟩ hS2 => ?_
    have hersp : e.regs.get64 .rsp = s.regs.get64 .rsp := hek .rsp (by simp)
    have hfr' : FrameOk I e fr := hfr.keep hersp fun a ha => by rw [hem]; exact byte_storeInt16_isSome _ _ hA ha
    have hnd' := List.nodup_cons.mp (by simpa using hnd : (o :: sv.map (·.2)).Nodup)
    have hxe : xlo e = xlo s := by funext x; simp only [xlo, hez]
    refine seq_xspills fr B sv hS2 hfr' (hFA.keep hersp)
      (fun q hq => hoff q (by simp [hq])) (by rw [hersp]; exact hal) hnd'.2
      fun d hdfr hddf hdk hdb hdl hdz => hQ d hdfr (by rw [hddf, hedf]) (hek.trans hdk) (fun x hx => ?_) ?_
        (hdz.trans hez)
    · rw [hersp] at hdb
      rw [hdb x (fun q hq => hx q (by simp [hq])), hem]
      exact byte_storeInt16_out _ _ hA (by have := hx (r, o) (by simp); simp only at this; omega)
    · intro q hq
      rw [hersp] at hdl hdb
      rcases List.mem_cons.mp hq with rfl | hq
      · intro i hi
        rw [hdb _ (fun q' hq' => by
          have hne : q'.2 ≠ o := fun e => hnd'.1 (e ▸ List.mem_map_of_mem hq')
          omega), hem, show (s.regs.get64 .rsp).toNat + B + 16 * o + i =
            (s.regs.get64 .rsp).toNat + (B + 16 * o) + i by omega, byte_storeInt16_lo _ _ hA hi]
        rw [xmm_lo]; rfl
      · intro i hi
        rw [hdl q hq i hi, hxe]

/-- The bytes the spill leaves at the register save area `A`: each
INTEGER argument register's eight at `A + 8 i`, the low eight of each
`%xmm`j at `A + 48 + 16 j` (of `s`, the state before the spill); all
of the area's bytes mapped. -/
def VaImage (m : DataMem) (A : Nat) (s : MachineData) : Prop :=
  (∀ i R, Backend.X64.argRegs[i]? = some R → Bytes8At m (A + 8 * i) (s.regs.get64 R)) ∧
  (∀ j x, xmmRegs[j]? = some x → Bytes8At m (A + 48 + 16 * j) (xlo s x)) ∧
  ∀ i < 176, (byte m (A + i)).isSome

theorem argRegs_zipIdx_mem {q : Reg64 × Nat} (h : q ∈ Backend.X64.argRegs.zipIdx) : q.1 ≠ .r11 ∧ q.2 < 6 := by
  simp only [Backend.X64.argRegs, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem xmmRegs_zipIdx_mem {q : RegMm × Nat} (h : q ∈ xmmRegs.zipIdx) : q.2 < 8 := by
  simp only [xmmRegs, List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The register save area spill** (`vaSpill`): nothing for a function
that is not variadic; for a variadic one, whose area at `rspOff r` is in
the frame and 16-byte aligned, the area gets `VaImage`, every other byte
and the registers but `r11` are kept. -/
theorem seq_vaSpill (c : FCtx) {Q : MachineData → Prop} {pc : Int64} {s : MachineData}
    (hS : Spans I pc (sized (vaSpill c))) (hfr : FrameOk I s c.fr) (hFA : FrameAv Av s c.fr)
    (hva : ∀ r, c.fr.va = some r → c.fr.rspOff r + 176 ≤ c.fr.size ∧
      ((s.regs.get64 .rsp).toNat + c.fr.rspOff r) % 16 = 0)
    (hQ : ∀ d, FrameOk I d c.fr → d.df = s.df → RegsKeep s d [.r11] → d.zmms = s.zmms →
      (∀ x, (∀ r, c.fr.va = some r → ¬ ((s.regs.get64 .rsp).toNat + c.fr.rspOff r ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.rspOff r + 176)) → byte d.dmem x = byte s.dmem x) →
      (∀ r, c.fr.va = some r → VaImage d.dmem ((s.regs.get64 .rsp).toNat + c.fr.rspOff r) s) → Q d) :
    SeqWpA I F Av Q pc (sized (vaSpill c)) s := by
  cases hv : c.fr.va with
  | none =>
    simp only [vaSpill, hv] at hS ⊢
    exact SeqWpA.nil (hQ s hfr rfl (RegsKeep.refl _ _) rfl (fun _ _ => rfl) (fun r h => by rw [hv] at h; cases h))
  | some r =>
    simp only [vaSpill, hv] at hS ⊢
    obtain ⟨hin, hal⟩ := hva r hv
    have hrsp := hfr.1
    refine seq_thenA (P := fun d1 => FrameOk I d1 c.fr ∧ d1.df = s.df ∧ RegsKeep s d1 [.r11] ∧
      (∀ x, (∀ q ∈ Backend.X64.argRegs.zipIdx, ¬ ((s.regs.get64 .rsp).toNat + c.fr.rspOff r + 8 * q.2 ≤ x ∧
        x < (s.regs.get64 .rsp).toNat + c.fr.rspOff r + 8 * q.2 + 8)) → byte d1.dmem x = byte s.dmem x) ∧
      (∀ q ∈ Backend.X64.argRegs.zipIdx,
        Bytes8At d1.dmem ((s.regs.get64 .rsp).toNat + c.fr.rspOff r + 8 * q.2) (s.regs.get64 q.1)) ∧
      d1.zmms = s.zmms) hS
      (fun hS1 hK => seq_gspills c.fr (c.fr.rspOff r) _ hS1 (fun q hq => (argRegs_zipIdx_mem hq).1) hfr hFA
        (fun q hq => by have := (argRegs_zipIdx_mem hq).2; omega) (by decide)
        fun d h0 h1 h2 h3 h4 h5 => hK d ⟨h0, h1, h2, h3, h4, h5⟩)
      fun d1 ⟨hfr1, hdf1, hk1, hb1, hl1, hz1⟩ hS2 => ?_
    have hr1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := hk1 .rsp (by simp)
    refine seq_xspills c.fr (c.fr.rspOff r + 48) _ hS2 hfr1 (hFA.keep hr1)
      (fun q hq => by have := xmmRegs_zipIdx_mem hq; omega) (by rw [hr1]; omega) (by decide)
      fun d h0 h1 h2 h3 h4 h5 => hQ d h0 (h1.trans hdf1) (hk1.trans h2) (h5.trans hz1) ?_ ?_
    · intro x hx
      have hx' := hx r hv
      rw [hr1] at h3
      rw [h3 x (fun q hq h => hx' (by have := xmmRegs_zipIdx_mem hq; omega)),
        hb1 x (fun q hq h => hx' (by have := (argRegs_zipIdx_mem hq).2; omega))]
    · intro r' hr'
      rw [hv] at hr'; cases hr'
      rw [hr1] at h3 h4
      have hxe : xlo d1 = xlo s := by funext x; simp only [xlo, hz1]
      refine ⟨fun i R hR k hk => ?_, fun j x hx k hk => ?_, fun i hi => ?_⟩
      · have hq : (R, i) ∈ Backend.X64.argRegs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hR
        have hi := (argRegs_zipIdx_mem hq).2
        rw [h3 _ (fun q hq' h => by have := xmmRegs_zipIdx_mem hq'; simp only at hi; omega)]
        exact hl1 _ hq k hk
      · have hq : (x, j) ∈ xmmRegs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hx
        have := h4 _ hq k hk
        rw [hxe] at this
        exact this
      · have hrd : d.regs.get64 .rsp = s.regs.get64 .rsp := (h2 .rsp (by simp)).trans hr1
        exact (h0.2 _ (by rw [hrd]; omega) (by rw [hrd]; omega)).1

theorem VaImage.congr {m : DataMem} {A : Nat} {s s' : MachineData}
    (hr : ∀ R ∈ Backend.X64.argRegs, s'.regs.get64 R = s.regs.get64 R) (hz : ZKeep s s')
    (h : VaImage m A s') : VaImage m A s := by
  refine ⟨fun i R hR => ?_, fun j x hx => ?_, h.2.2⟩
  · rw [← hr R (List.mem_of_getElem? hR)]; exact h.1 i R hR
  · have : xlo s' x = xlo s x := by unfold xlo; rw [hz x (List.mem_of_getElem? hx)]
    rw [← this]; exact h.2.1 j x hx

theorem VaImage.mono {m m' : DataMem} {A : Nat} {s : MachineData}
    (hm : ∀ i < 176, byte m' (A + i) = byte m (A + i)) (h : VaImage m A s) : VaImage m' A s := by
  refine ⟨fun i R hR k hk => ?_, fun j x hx k hk => ?_, fun i hi => by rw [hm i hi]; exact h.2.2 i hi⟩
  · have hi : i < 6 := by
      have := (List.getElem?_eq_some_iff.mp hR).1; simpa [Backend.X64.argRegs] using this
    rw [show A + 8 * i + k = A + (8 * i + k) by omega, hm _ (by omega), ← show A + 8 * i + k = A + (8 * i + k) by omega]
    exact h.1 i R hR k hk
  · have hj : j < 8 := by
      have := (List.getElem?_eq_some_iff.mp hx).1; simpa [xmmRegs] using this
    rw [show A + 48 + 16 * j + k = A + (48 + 16 * j + k) by omega, hm _ (by omega),
      ← show A + 48 + 16 * j + k = A + (48 + 16 * j + k) by omega]
    exact h.2.1 j x hx k hk

end Store

/-! ## The register save area of an activation -/

/-- A byte of the activation's register save area (a variadic function's,
`Frame.va`; none for any other). -/
def VaByte (E : ECtx) (a : Mx.Act) (x : Nat) : Prop :=
  ∃ r, (fctx E a).fr.va = some r ∧ a.base - r ≤ x ∧ x < a.base - r + C.vaRegSaveSize

theorem vaByte_none {E : ECtx} {a : Mx.Act} (h : a.fn.va = none) (x : Nat) : ¬ VaByte E a x := by
  rintro ⟨r, hr, -⟩
  have : (Frame.ofFunc a.fn (E.al a.fn)).va = none := va_none h
  change (Frame.ofFunc a.fn (E.al a.fn)).va = some r at hr
  rw [this] at hr; cases hr

/-- The register save area lies in the frame, between the save slots and
the return address. -/
theorem VaByte.range {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat} (h : VaByte E a x) :
    ∃ r, (Frame.ofFunc a.fn (E.al a.fn)).va = some r ∧ a.base - r ≤ x ∧ x + 8 < a.base ∧
      x < a.base - r + 176 ∧ r ≤ Frame.saveBase a.fn ∧ r ≤ (Frame.ofFunc a.fn (E.al a.fn)).size ∧
      r % 16 = 0 ∧ 8 + 176 ≤ r ∧ (Frame.ofFunc a.fn (E.al a.fn)).size ≤ a.base := by
  obtain ⟨r, hr, h1, h2⟩ := h
  have hr' : (Frame.ofFunc a.fn (E.al a.fn)).va = some r := hr
  have hge := va_ge hr'
  have hat := va_at hr'
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.spillBase; have := L.edgeBase; have := L.edgeEnd
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hin := hok.2.2.2.2.1
  have h176 : C.vaRegSaveSize = 176 := rfl
  exact ⟨r, hr', h1, by omega, by omega, hat.2.2.1, by omega, hat.2.2.2, hge, by omega⟩

theorem VaByte.not_save {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat} (h : VaByte E a x) :
    ¬ SaveByte E a x := by
  obtain ⟨r, -, h1, h2, h3, hsb, hsz, -, -, hb⟩ := h.range hok
  rintro ⟨R, o, ho, h4, h5⟩
  have := save_at (f := a.fn) (a := E.al a.fn) ho
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.spillBase; have := L.edgeBase; have := L.edgeEnd
  omega

theorem VaByte.not_spill {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat} (h : VaByte E a x) {k : Nat}
    (hk : k < (Frame.ofFunc a.fn (E.al a.fn)).spills) :
    ¬ (a.sp + (fctx E a).fr.spillOff k ≤ x ∧ x < a.sp + (fctx E a).fr.spillOff k + 8) := by
  obtain ⟨r, -, h1, h2, h3, hsb, hsz, -, -, hb⟩ := h.range hok
  have hin := spill_in (a := E.al a.fn) hk
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.spillBase
  have hsz' : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hsp : a.sp = a.base - (Frame.ofFunc a.fn (E.al a.fn)).size := by unfold Mx.Act.sp; rw [hsz']
  have hoff : (fctx E a).fr.spillOff k =
      (Frame.ofFunc a.fn (E.al a.fn)).size - ((Frame.ofFunc a.fn (E.al a.fn)).spillBase + 8 * (k + 1)) :=
    spillOff_eq k
  rw [hoff, hsp]
  generalize (Frame.ofFunc a.fn (E.al a.fn)).size = S at *
  generalize (Frame.ofFunc a.fn (E.al a.fn)).spillBase = SB at *
  omega

end VerifiedCC.Proof.Emit
