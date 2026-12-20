/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.NoAcc

/-!
# Emission proof toolkit: the homes of virtual registers

A virtual register's *home* (`Backend/X64/Frame.lean`, `FCtx.ldV`,
`FCtx.stV`) is its register, or its spill slot at
`rsp + spillOff k`. `HomeVal c d v x`: in machine data `d`, `v`'s home
holds the 64-bit value `x` (`load64` of the spill slot's bytes).

* `seq_ldRsp`, `seq_stRsp`, `seq_leaRsp`: the frame accesses through
  `rsp`, for offsets that fit a 32-bit displacement and for the
  large-offset forms (through the destination itself, or `r11`).
* `seq_ldV`: `c.ldV R v` sets `R` to the home's value and changes nothing
  else.
* `seq_stV`: `c.stV v R` stores `R` into the home (`StoredHome`: exactly
  the home changes, plus `r11` for a large spill offset); then
  `HomeVal` holds of the stored value (`StoredHome.homeVal`), every byte
  outside the slot is unchanged (`StoredHome.byte_out`), and so is every
  other home (`StoredHome.homeVal_other`).

All under the hypotheses that the slot's bytes are mapped (and, for a
store, not read-only), and that the image may execute the code
(`Spans`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/- `fits32 n` for a variable `n` unfolds to a `Nat` subtraction that the
elaborator would evaluate one step per unit of `2 ^ 31` when it compares
two copies of `ldRsp R n` (or `Spans`/`SeqWp` of it); it is irreducible. -/

/-! ### Arithmetic on addresses -/

theorem bv_add_ofNat_toNat (x : BitVec 64) (n : Nat) (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem readBytes_lt {m : DataMem} {A n : Nat} {bs : List (BitVec 8)} (hr : readBytes (byte m) A n = some bs)
    (hn : 0 < n) : A + n ≤ 2 ^ 64 := by
  obtain ⟨hl, hk⟩ := mapM_range_some n bs hr
  have := hk (n - 1) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at this
  have := byte_lt this; omega

theorem ofInt_natCast64 (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]

theorem fits32_lt {n : Nat} (h : fits32 (n : Int) = true) : n < 2 ^ 31 := by
  simp [fits32] at h; omega

theorem set64_set64 (r : Reg64s) (R : Reg64) (a b : BitVec 64) : (r.set64 R a).set64 R b = r.set64 R b := by
  cases R <;> rfl

/-! ### One instruction as a sequence -/

variable {I : Image} {F : Fault → Prop}

/-- A one-directive sequence from the directive's effect tree. -/
theorem SeqWp.one {Q : MachineData → Prop} {pc : Int64} {d : Directive} {s : MachineData}
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.dmem F (fun st => st.pc = pc + .ofNat (dirSize d) ∧ SeqWp I F Q (pc + .ofNat (dirSize d)) [] st.data)
        (d.interp s ⟨pc, pc + .ofNat (dirSize d)⟩ (fun d' => .done ⟨d', pc + .ofNat (dirSize d)⟩)
          (fun pc' d' => .done ⟨d', pc'⟩))) :
    SeqWp I F Q pc (sized [d]) s := h

/-- The head of a sequence from its effect tree. -/
theorem SeqWp.head {Q : MachineData → Prop} {pc : Int64} {d : Directive} {cs : Code} {s : MachineData}
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.dmem F (fun st => st.pc = pc + .ofNat (dirSize d) ∧ SeqWp I F Q (pc + .ofNat (dirSize d)) (sized cs) st.data)
        (d.interp s ⟨pc, pc + .ofNat (dirSize d)⟩ (fun d' => .done ⟨d', pc + .ofNat (dirSize d)⟩)
          (fun pc' d' => .done ⟨d', pc'⟩))) :
    SeqWp I F Q pc (sized (d :: cs)) s := h

/-- The head of a sequence from its effect tree, for any rest. -/
theorem SeqWp.headR {Q : MachineData → Prop} {pc : Int64} {d : Directive} {rest : List (Kraken.Sized Directive)}
    {s : MachineData}
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.dmem F (fun st => st.pc = pc + .ofNat (dirSize d) ∧ SeqWp I F Q (pc + .ofNat (dirSize d)) rest st.data)
        (d.interp s ⟨pc, pc + .ofNat (dirSize d)⟩ (fun d' => .done ⟨d', pc + .ofNat (dirSize d)⟩)
          (fun pc' d' => .done ⟨d', pc'⟩))) :
    SeqWp I F Q pc (⟨d, dirSize d⟩ :: rest) s := h

theorem Spans.head {pc : Int64} {d : Directive} {cs : Code} (h : Spans I pc (sized (d :: cs))) :
    I.canExec ⟨pc, pc + .ofNat (dirSize d)⟩ := h.1

theorem Spans.tail {pc : Int64} {d : Directive} {cs : Code} (h : Spans I pc (sized (d :: cs))) :
    Spans I (pc + .ofNat (dirSize d)) (sized cs) := h.2

/-! ### Granted accesses (issue #998)

The `A` forms (`SeqWpA`) of this file's lemmas take `Av`, the condition
on the accesses the permissions grant, and an obligation for each memory
access: `NatAv Av lo n`, every access of the `n` bytes from `lo` meets
`Av` (for a home, `HomeAv`). The unsuffixed forms are the `A` forms for
the condition every access meets. -/

section Granted
variable {Av : DataAccess → Prop}

/-- Every access of the `n` bytes from `lo` satisfies `Av`. -/
def NatAv (Av : DataAccess → Prop) (lo n : Nat) : Prop :=
  ∀ a : DataAccess, a.span.lower.val = lo → a.span.upper.val = lo + n → Av a

theorem NatAv.true (lo n : Nat) : NatAv (fun _ => True) lo n := fun _ _ _ => trivial

theorem NatAv.read {lo n : Nat} (h : NatAv Av lo n) {A : BitVec 64} (he : A.toNat = lo) (hlt : lo + n ≤ 2 ^ 64) :
    Av (.read (accSpan A n)) :=
  h _ he (by simp only [DataAccess.span, accSpan_upper]; omega)

theorem NatAv.write {lo n : Nat} (h : NatAv Av lo n) {A : BitVec 64} (he : A.toNat = lo) (hlt : lo + n ≤ 2 ^ 64) :
    Av (.write (accSpan A n)) :=
  h _ he (by simp only [DataAccess.span, accSpan_upper]; omega)

theorem SeqWpA.one {Q : MachineData → Prop} {pc : Int64} {d : Directive} {s : MachineData}
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpA I s.dmem Av F (fun st => st.pc = pc + .ofNat (dirSize d) ∧ SeqWpA I F Av Q (pc + .ofNat (dirSize d)) [] st.data)
        (d.interp s ⟨pc, pc + .ofNat (dirSize d)⟩ (fun d' => .done ⟨d', pc + .ofNat (dirSize d)⟩)
          (fun pc' d' => .done ⟨d', pc'⟩))) :
    SeqWpA I F Av Q pc (sized [d]) s := h

theorem SeqWpA.head {Q : MachineData → Prop} {pc : Int64} {d : Directive} {cs : Code} {s : MachineData}
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpA I s.dmem Av F (fun st => st.pc = pc + .ofNat (dirSize d) ∧
          SeqWpA I F Av Q (pc + .ofNat (dirSize d)) (sized cs) st.data)
        (d.interp s ⟨pc, pc + .ofNat (dirSize d)⟩ (fun d' => .done ⟨d', pc + .ofNat (dirSize d)⟩)
          (fun pc' d' => .done ⟨d', pc'⟩))) :
    SeqWpA I F Av Q pc (sized (d :: cs)) s := h

theorem SeqWpA.headR {Q : MachineData → Prop} {pc : Int64} {d : Directive} {rest : List (Kraken.Sized Directive)}
    {s : MachineData}
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpA I s.dmem Av F (fun st => st.pc = pc + .ofNat (dirSize d) ∧ SeqWpA I F Av Q (pc + .ofNat (dirSize d)) rest st.data)
        (d.interp s ⟨pc, pc + .ofNat (dirSize d)⟩ (fun d' => .done ⟨d', pc + .ofNat (dirSize d)⟩)
          (fun pc' d' => .done ⟨d', pc'⟩))) :
    SeqWpA I F Av Q pc (⟨d, dirSize d⟩ :: rest) s := h

theorem noAcc_ldImm (R : Reg64) (v : BitVec 64) : NoAccCode (ldImm R v) := by
  unfold ldImm; split <;> noacc_code

theorem noAcc_leaRsp (R : Reg64) (n : Nat) : NoAccCode (leaRsp R n) := by
  unfold leaRsp; split
  · noacc_code
  · exact NoAccCode.append (noAcc_ldImm _ _) (by noacc_code)

end Granted

/-! ### Frame accesses through `rsp` -/

/-- `ldImm R v` followed by `cs`: `cs` runs with `v` in `R`. -/
theorem SeqWpA.ldImm_append {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData}
    {R : Reg64} {v : BitVec 64}
    {cs : Code} (hS : Spans I pc (sized (ldImm R v ++ cs)))
    (h : ∀ pc', Spans I pc' (sized cs) → SeqWpA I F Av Q pc' (sized cs) { s with regs := s.regs.set64 R v }) :
    SeqWpA I F Av Q pc (sized (ldImm R v ++ cs)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold ldImm at hS ⊢
  by_cases hv : v = immSpecial
  · simp only [hv, ite_true, List.cons_append, List.nil_append] at hS ⊢
    refine SeqWpA.head (wpA_noAcc (by noacc) (wp_imm hS.head ⟨rfl, ?_⟩))
    refine SeqWpA.head (wpA_noAcc (by noacc) (wp_not64 hS.tail.head ⟨rfl, ?_⟩))
    have := h _ hS.tail.tail
    simpa only [get64_set64_same, set64_set64, BitVec.not_not, hv] using this
  · simp only [hv, ite_false, List.cons_append, List.nil_append] at hS ⊢
    exact SeqWpA.head (wpA_noAcc (by noacc) (wp_imm hS.head ⟨rfl, h _ hS.tail⟩))

theorem SeqWp.ldImm_append {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64} {v : BitVec 64}
    {cs : Code} (hS : Spans I pc (sized (ldImm R v ++ cs)))
    (h : ∀ pc', Spans I pc' (sized cs) → SeqWp I F Q pc' (sized cs) { s with regs := s.regs.set64 R v }) :
    SeqWp I F Q pc (sized (ldImm R v ++ cs)) s :=
  (SeqWpA.ldImm_append (Av := fun _ => True) hS fun pc' h' => SeqWp.toA (fun _ => trivial) (h pc' h')).toSeqWp

/-- `R := [rsp + n]`. -/
theorem seq_ldRspA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {n : Nat} {bs : List (BitVec 8)} (hS : Spans I pc (sized (ldRsp R n))) (hR : R ≠ .rsp)
    (hr : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + n) 8 = some bs)
    (hav : NatAv Av ((s.regs.get64 .rsp).toNat + n) 8)
    (hQ : Q { s with regs := s.regs.set64 R (ofBytes bs) }) :
    SeqWpA I F Av Q pc (sized (ldRsp R n)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hlt := readBytes_lt hr (by decide)
  have hA : ((s.regs.get64 .rsp) + BitVec.ofNat 64 n).toNat = (s.regs.get64 .rsp).toNat + n :=
    bv_add_ofNat_toNat _ _ (by omega)
  unfold ldRsp at hS ⊢
  split
  · rename_i hf
    simp only [hf, ite_true] at hS
    refine SeqWpA.one (wpA_ld64 hS.head (eaddr_atReg _ _ _ _) ?_ ?_ ⟨⟨rfl, hQ⟩, trivial⟩)
    · rw [ofInt_natCast64, hA]; exact hr
    · rw [ofInt_natCast64]; exact hav.read hA hlt
  · rename_i hf
    simp only [hf, ite_false, Bool.false_eq_true] at hS
    refine SeqWpA.ldImm_append hS fun _ hS' => ?_
    refine SeqWpA.one (wpA_ld64 (bs := bs) hS'.head (eaddr_atRegIdx _ _ _ _) ?_ ?_ ⟨⟨rfl, ?_⟩, trivial⟩)
    · simp only [get64_set64_same, get64_set64_other _ (Ne.symm hR)]
      rw [hA]; exact hr
    · simp only [get64_set64_same, get64_set64_other _ (Ne.symm hR)]
      exact hav.read hA hlt
    · exact SeqWpA.nil (by simpa [set64_set64] using hQ)

theorem seq_ldRsp {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64} {n : Nat}
    {bs : List (BitVec 8)} (hS : Spans I pc (sized (ldRsp R n))) (hR : R ≠ .rsp)
    (hr : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + n) 8 = some bs)
    (hQ : Q { s with regs := s.regs.set64 R (ofBytes bs) }) :
    SeqWp I F Q pc (sized (ldRsp R n)) s :=
  (seq_ldRspA hS hR hr (NatAv.true _ _) hQ).toSeqWp

/-- `[rsp + n] := R` (`R ≠ r11`; the large form sets `r11` to `n`). -/
theorem seq_stRspA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {n : Nat} {old : List (BitVec 8)} (hS : Spans I pc (sized (stRsp n R))) (hR : R ≠ .r11)
    (hr : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + n) 8 = some old)
    (hW : ∀ x, (s.regs.get64 .rsp).toNat + n ≤ x → x < (s.regs.get64 .rsp).toNat + n + 8 → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av ((s.regs.get64 .rsp).toNat + n) 8)
    (hQ : ∀ r, (r = s.regs ∨ r = s.regs.set64 .r11 (BitVec.ofNat 64 n)) →
      Q { s with regs := r,
                 dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + n)) 8 (s.regs.get64 R).toInt }) :
    SeqWpA I F Av Q pc (sized (stRsp n R)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hlt := readBytes_lt hr (by decide)
  have hA : ((s.regs.get64 .rsp) + BitVec.ofNat 64 n).toNat = (s.regs.get64 .rsp).toNat + n :=
    bv_add_ofNat_toNat _ _ (by omega)
  have hAe : (s.regs.get64 .rsp) + BitVec.ofNat 64 n = BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + n) := by
    apply BitVec.eq_of_toNat_eq; rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)]
  unfold stRsp at hS ⊢
  split
  · rename_i hf
    simp only [hf, ite_true] at hS
    refine SeqWpA.one (wpA_st (w := .W64) (old := old) hS.head (eaddr_atReg _ _ _ _) ?_ ?_ ?_ ⟨⟨rfl, ?_⟩, trivial⟩)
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
    have hRv : (s.regs.set64 .r11 (BitVec.ofNat 64 n)).get64 R = s.regs.get64 R :=
      get64_set64_other _ hR _
    refine SeqWpA.one (wpA_st (w := .W64) (old := old) hS'.head (eaddr_atRegIdx _ _ _ _) ?_ ?_ ?_ ⟨⟨rfl, ?_⟩, trivial⟩)
    · simp only [hrsp, h11, hA]; exact hr
    · simp only [hrsp, h11, hA]; exact hW
    · simp only [hrsp, h11]; exact hav.write hA hlt
    · refine SeqWpA.nil ?_
      simp only [hrsp, h11, hAe, hRv]; simpa using hQ _ (Or.inr rfl)

theorem seq_stRsp {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64} {n : Nat}
    {old : List (BitVec 8)} (hS : Spans I pc (sized (stRsp n R))) (hR : R ≠ .r11)
    (hr : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + n) 8 = some old)
    (hW : ∀ x, (s.regs.get64 .rsp).toNat + n ≤ x → x < (s.regs.get64 .rsp).toNat + n + 8 → ¬ I.ReadOnlyAt x)
    (hQ : ∀ r, (r = s.regs ∨ r = s.regs.set64 .r11 (BitVec.ofNat 64 n)) →
      Q { s with regs := r,
                 dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + n)) 8 (s.regs.get64 R).toInt }) :
    SeqWp I F Q pc (sized (stRsp n R)) s :=
  (seq_stRspA hS hR hr hW (NatAv.true _ _) hQ).toSeqWp

/-- `R := rsp + n`. -/
theorem seq_leaRsp {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64} {n : Nat}
    (hS : Spans I pc (sized (leaRsp R n))) (hR : R ≠ .rsp)
    (hQ : ∀ st, Q { s with regs := s.regs.set64 R (s.regs.get64 .rsp + BitVec.ofNat 64 n), status := st }) :
    SeqWp I F Q pc (sized (leaRsp R n)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold leaRsp at hS ⊢
  split
  · rename_i hf
    simp only [hf, ite_true] at hS
    refine SeqWp.one (wp_lea hS.head rfl (eaddr_atReg _ _ _ _) ⟨rfl, ?_⟩)
    rw [ofInt_natCast64]; exact hQ s.status
  · rename_i hf
    simp only [hf, ite_false, Bool.false_eq_true] at hS
    refine SeqWp.ldImm_append hS fun _ hS' => ?_
    refine SeqWp.one (wp_add64 hS'.head fun st => ⟨rfl, ?_⟩)
    simp only [get64_set64_same, get64_set64_other _ (Ne.symm hR), set64_set64]
    rw [BitVec.add_comm]; exact hQ st


/-- `seq_leaRsp`: no access. -/
theorem seq_leaRspA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {n : Nat} (hS : Spans I pc (sized (leaRsp R n))) (hR : R ≠ .rsp)
    (hQ : ∀ st, Q { s with regs := s.regs.set64 R (s.regs.get64 .rsp + BitVec.ofNat 64 n), status := st }) :
    SeqWpA I F Av Q pc (sized (leaRsp R n)) s :=
  SeqWp.toA_noAcc (noAcc_leaRsp R n) (seq_leaRsp hS hR hQ)

/-! ### Homes -/

/-- In `d`, the home of `v` holds `x`. -/
def HomeVal (c : FCtx) (d : MachineData) (v : Mx.VReg) (x : BitVec 64) : Prop :=
  match c.a.loc v with
  | .reg S => d.regs.get64 S = x
  | .spill k => load64 d.dmem ((d.regs.get64 .rsp).toNat + c.fr.spillOff k) = some x

/-- Every access of `v`'s spill slot (if it has one) satisfies `Av`. -/
def HomeAv (c : FCtx) (Av : DataAccess → Prop) (d : MachineData) (v : Mx.VReg) : Prop :=
  ∀ k, c.a.loc v = .spill k → NatAv Av ((d.regs.get64 .rsp).toNat + c.fr.spillOff k) 8

theorem HomeAv.true (c : FCtx) (d : MachineData) (v : Mx.VReg) : HomeAv c (fun _ => True) d v :=
  fun _ _ => NatAv.true _ _

theorem HomeAv.of_rsp {c : FCtx} {Av : DataAccess → Prop} {s d : MachineData} {v : Mx.VReg}
    (he : d.regs.get64 .rsp = s.regs.get64 .rsp) (h : HomeAv c Av s v) : HomeAv c Av d v := by
  intro k hk; rw [he]; exact h k hk

/-- `R := v`. -/
theorem seq_ldVA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {R : Reg64} {v : Mx.VReg} {x : BitVec 64} (hS : Spans I pc (sized (c.ldV R v))) (hR : R ≠ .rsp)
    (hv : HomeVal c s v x) (hav : HomeAv c Av s v) (hQ : Q { s with regs := s.regs.set64 R x }) :
    SeqWpA I F Av Q pc (sized (c.ldV R v)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold HomeVal at hv
  unfold FCtx.ldV at hS ⊢
  split
  · rename_i S hS'
    simp only [hS'] at hv hS
    refine SeqWpA.one (wpA_noAcc (by noacc) (wp_mov64 hS.head ⟨rfl, SeqWpA.nil ?_⟩))
    rw [hv]; exact hQ
  · rename_i k hk
    simp only [hk] at hv hS
    rw [load64_cat8] at hv
    cases hb : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8 with
    | none => rw [hb] at hv; cases hv
    | some bs =>
      rw [hb] at hv
      have hx : ofBytes bs = x := Option.some.inj hv
      subst hx
      exact seq_ldRspA hS hR hb (hav k hk) hQ

theorem seq_ldV {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {R : Reg64}
    {v : Mx.VReg} {x : BitVec 64} (hS : Spans I pc (sized (c.ldV R v))) (hR : R ≠ .rsp)
    (hv : HomeVal c s v x) (hQ : Q { s with regs := s.regs.set64 R x }) :
    SeqWp I F Q pc (sized (c.ldV R v)) s :=
  (seq_ldVA hS hR hv (HomeAv.true _ _ _) hQ).toSeqWp

/-- What `c.stV v R` leaves: `v`'s home holds `x`, nothing else changed
(but `r11` for a large spill offset), the direction flag kept. -/
def StoredHome (c : FCtx) (s d : MachineData) (v : Mx.VReg) (x : BitVec 64) : Prop :=
  d.df = s.df ∧
  match c.a.loc v with
  | .reg S => d.regs = s.regs.set64 S x ∧ d.dmem = s.dmem
  | .spill k => RegsKeep s d [.r11] ∧
      d.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.spillOff k)) 8 x.toInt

/-- `v := R` (`R ≠ r11`), which writes no vector register. -/
theorem seq_stVZA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {R : Reg64} {v : Mx.VReg} (hS : Spans I pc (sized (c.stV v R))) (hR : R ≠ .r11)
    (hmap : ∀ k, c.a.loc v = .spill k →
      (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
      ∀ x, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x →
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt x)
    (hav : HomeAv c Av s v)
    (hQ : ∀ d, StoredHome c s d v (s.regs.get64 R) → d.zmms = s.zmms → Q d) :
    SeqWpA I F Av Q pc (sized (c.stV v R)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold FCtx.stV at hS ⊢
  split
  · rename_i S hS'
    simp only [hS'] at hS
    refine SeqWpA.one (wpA_noAcc (by noacc) (wp_mov64 hS.head ⟨rfl, SeqWpA.nil (hQ _ ?_ rfl)⟩))
    simp [StoredHome, hS']
  · rename_i k hk
    simp only [hk] at hS
    obtain ⟨hm, hW⟩ := hmap k hk
    cases hold : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8 with
    | none => rw [hold] at hm; cases hm
    | some old =>
      refine seq_stRspA hS hR hold hW (hav k hk) fun r hr => hQ _ ?_ rfl
      simp only [StoredHome, hk, true_and, and_true]
      rcases hr with rfl | rfl
      · exact RegsKeep.refl _ _
      · intro r' hr'; exact get64_set64_other _ (by simpa using hr') _

/-- `v := R` (`R ≠ r11`). -/
theorem seq_stVA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    {R : Reg64} {v : Mx.VReg} (hS : Spans I pc (sized (c.stV v R))) (hR : R ≠ .r11)
    (hmap : ∀ k, c.a.loc v = .spill k →
      (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
      ∀ x, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x →
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt x)
    (hav : HomeAv c Av s v)
    (hQ : ∀ d, StoredHome c s d v (s.regs.get64 R) → Q d) :
    SeqWpA I F Av Q pc (sized (c.stV v R)) s :=
  seq_stVZA hS hR hmap hav fun d h _ => hQ d h

theorem seq_stVZ {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {R : Reg64}
    {v : Mx.VReg} (hS : Spans I pc (sized (c.stV v R))) (hR : R ≠ .r11)
    (hmap : ∀ k, c.a.loc v = .spill k →
      (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
      ∀ x, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x →
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt x)
    (hQ : ∀ d, StoredHome c s d v (s.regs.get64 R) → d.zmms = s.zmms → Q d) :
    SeqWp I F Q pc (sized (c.stV v R)) s :=
  (seq_stVZA hS hR hmap (HomeAv.true _ _ _) hQ).toSeqWp

theorem seq_stV {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {R : Reg64}
    {v : Mx.VReg} (hS : Spans I pc (sized (c.stV v R))) (hR : R ≠ .r11)
    (hmap : ∀ k, c.a.loc v = .spill k →
      (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
      ∀ x, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x →
        x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt x)
    (hQ : ∀ d, StoredHome c s d v (s.regs.get64 R) → Q d) :
    SeqWp I F Q pc (sized (c.stV v R)) s :=
  (seq_stVA hS hR hmap (HomeAv.true _ _ _) hQ).toSeqWp

/-- After the store, the home holds the stored value. -/
theorem StoredHome.homeVal {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64}
    (h : StoredHome c s d v x)
    (hmap : ∀ k, c.a.loc v = .spill k →
      (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ 2 ^ 64) :
    HomeVal c d v x := by
  obtain ⟨-, h⟩ := h
  unfold HomeVal
  split at h
  · rename_i S hS'
    rw [h.1, get64_set64_same]
  · rename_i k hk
    obtain ⟨hk', hm⟩ := h
    have hrsp : d.regs.get64 .rsp = s.regs.get64 .rsp := hk' .rsp (by simp)
    rw [hrsp, hm, load64_cat8]
    have hA := hmap k hk
    have : readBytes (byte (Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.spillOff k)) 8 x.toInt))
        ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8 = some (bytesOf x) := by
      apply mapM_range_of 8 _ (by simp [bytesOf])
      intro i hi
      rw [byte_storeInt8 _ _ _ hA, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      simp
    rw [this]; simp [ofBytes_bytesOf]

/-- After the store to a spill slot, every byte outside it is unchanged. -/
theorem StoredHome.byte_out {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64} {k : Nat}
    (h : StoredHome c s d v x) (hk : c.a.loc v = .spill k)
    (hA : (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ 2 ^ 64) (a : Nat)
    (ha : ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ a ∧ a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8)) :
    byte d.dmem a = byte s.dmem a := by
  obtain ⟨-, h⟩ := h
  simp only [hk] at h
  rw [h.2, byte_storeInt8 _ _ _ hA, ite_eq_right_of_eq_false _ _ (eq_false ha)]

/-- A register home store changes no memory. -/
theorem StoredHome.dmem_reg {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64} {S : Reg64}
    (h : StoredHome c s d v x) (hk : c.a.loc v = .reg S) : d.dmem = s.dmem := by
  obtain ⟨-, h⟩ := h
  simp only [hk] at h
  exact h.2

/-- `rsp` is unchanged by a home store (a register home is never `rsp`). -/
theorem StoredHome.rsp {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64}
    (h : StoredHome c s d v x) (hS : ∀ S, c.a.loc v = .reg S → S ≠ .rsp) :
    d.regs.get64 .rsp = s.regs.get64 .rsp := by
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i S hS'
    rw [h.1, get64_set64_other _ (Ne.symm (hS S hS'))]
  · exact h.1 .rsp (by simp)

theorem mapM_congr' {β : Type} {f g : Nat → Option β} :
    ∀ (l : List Nat), (∀ i ∈ l, f i = g i) → l.mapM f = l.mapM g
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.mapM_cons, h i (by simp), mapM_congr' l (fun j hj => h j (by simp [hj]))]

/-- Reads of bytes that agree agree. -/
theorem readBytes_congr {m m' : Nat → Option (BitVec 8)} {a n : Nat} (h : ∀ i < n, m (a + i) = m' (a + i)) :
    readBytes m a n = readBytes m' a n :=
  mapM_congr' _ fun i hi => h i (List.mem_range.mp hi)

/-- Every other home keeps its value across a home store, when the two
homes are apart: a different register (not `r11`, not `rsp` under a
spill home), or a disjoint spill slot. -/
theorem StoredHome.homeVal_other {c : FCtx} {s d : MachineData} {v v' : Mx.VReg} {x y : BitVec 64}
    (h : StoredHome c s d v x) (hv' : HomeVal c s v' y)
    (hreg : ∀ S', c.a.loc v' = .reg S' → S' ≠ .r11 ∧ ∀ S, c.a.loc v = .reg S → S ≠ S')
    (hspill : ∀ k', c.a.loc v' = .spill k' →
      (∀ S, c.a.loc v = .reg S → S ≠ .rsp) ∧
      ∀ k, c.a.loc v = .spill k →
        ((s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ 2 ^ 64) ∧
        (c.fr.spillOff k' + 8 ≤ c.fr.spillOff k ∨ c.fr.spillOff k + 8 ≤ c.fr.spillOff k')) :
    HomeVal c d v' y := by
  obtain ⟨-, h⟩ := h
  unfold HomeVal at hv' ⊢
  split at hv'
  · rename_i S' hS'
    obtain ⟨h11, hne⟩ := hreg S' hS'
    split at h
    · rename_i S hS
      rw [h.1, get64_set64_other _ (Ne.symm (hne S hS))]; exact hv'
    · rw [h.1 S' (by simpa using h11)]; exact hv'
  · rename_i k' hk'
    obtain ⟨hrsp, hdis⟩ := hspill k' hk'
    split at h
    · rename_i S hS
      rw [h.1, h.2, get64_set64_other _ (Ne.symm (hrsp S hS))]; exact hv'
    · rename_i k hk
      obtain ⟨hA, hd⟩ := hdis k hk
      obtain ⟨hk1, hm⟩ := h
      rw [hk1 .rsp (by simp), hm, load64_cat8]
      rw [load64_cat8] at hv'
      rw [readBytes_congr (m' := byte s.dmem)]; · exact hv'
      intro i hi
      rw [byte_storeInt8 _ _ _ hA, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

end VerifiedCC.Proof.Emit
