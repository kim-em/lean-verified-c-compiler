/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Sim

/-!
# Codegen proof: the environment's memory

When the environment hands control back, its reads and writes avoid the
reserved bytes (otherwise the source goes wrong). The machine's reads are
then reads the source can make, the machine's writes can be replayed on
flat memory, and the flat memory after the environment had control can be
chosen to agree with the machine's outside the bytes reserved afterwards.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen

theorem byte_isSome_lt {m : DataMem} {a : Nat} (h : (byte m a).isSome) : a < 2 ^ 64 := by
  unfold byte at h
  by_cases ha : a < 2 ^ 64
  · exact ha
  · rw [ite_f ha] at h; cases h

theorem byte_insert (m : DataMem) {a : Nat} (ha : a < 2 ^ 64) (v : BitVec 8) (b : Nat) :
    byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) b = if b = a then some v else byte m b := by
  unfold byte
  by_cases hb : b < 2 ^ 64
  · rw [ite_t hb, ite_t hb, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases hab : b = a
    · subst hab; simp
    · have : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply hab
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
      simp [this, hab]
  · rw [ite_f hb, ite_f hb, ite_f (by omega)]

/-- The machine's writes keep the mapping, and the bytes they do not hit. -/
theorem applyWrites_keep {m mw : DataMem} {w : Writes} (h : X64.ApplyWrites m w mw) :
    ∀ a, (byte mw a).isSome = (byte m a).isSome ∧ ((∀ aw ∈ w, aw.1 ≠ a) → byte mw a = byte m a) := by
  induction h with
  | nil => exact fun a => ⟨rfl, fun _ => rfl⟩
  | @cons m a₀ v w m' hs _ ih =>
    intro a
    have hlt := byte_isSome_lt hs
    obtain ⟨i1, i2⟩ := ih a
    rw [byte_insert m hlt v a] at i1 i2
    refine ⟨?_, fun hw => ?_⟩
    · rw [i1]; by_cases ha : a = a₀
      · subst ha; rw [ite_t rfl]; exact hs.symm
      · rw [ite_f ha]
    · have ha : a ≠ a₀ := fun e => hw (a₀, v) (List.mem_cons_self ..) e.symm
      rw [i2 fun aw haw => hw aw (List.mem_cons_of_mem _ haw), ite_f ha]

/-- Replaying the machine's writes on flat memory. -/
theorem applyWrites_flat {R : Nat → Prop} {m mw : DataMem} {w : Writes} (h : X64.ApplyWrites m w mw) :
    ∀ {fmem : Flat.FMem}, MemRel R fmem m → (∀ aw ∈ w, ¬ R aw.1) →
      ∃ mwf, Flat.ApplyWrites fmem w mwf ∧ MemRel R mwf mw := by
  induction h with
  | nil => exact fun hr _ => ⟨_, .nil, hr⟩
  | @cons m a₀ v w m' hs _ ih =>
    intro fmem hr hw
    have hlt := byte_isSome_lt hs
    have hR0 : ¬ R a₀ := hw (a₀, v) (List.mem_cons_self ..)
    have hf0 : (fmem a₀).isSome := by rw [← (hr a₀).1]; exact hs
    have hwb : Flat.writeBytes fmem a₀ [v] =
        some fun j => if a₀ ≤ j ∧ j < a₀ + [v].length then [v][j - a₀]? else fmem j := by
      unfold Flat.writeBytes
      rw [ite_t (by simpa using hf0)]
    have hr1 : MemRel R (fun j => if a₀ ≤ j ∧ j < a₀ + [v].length then [v][j - a₀]? else fmem j)
        (m.insert (BitVec.ofNat 64 a₀) (UInt8.ofBitVec v)) := by
      intro b
      rw [byte_insert m hlt v b]
      by_cases hb : b = a₀
      · subst hb; simp
      · rw [ite_f hb]; dsimp only; rw [ite_f (by simp; omega)]; exact hr b
    obtain ⟨mwf, h1, h2⟩ := ih hr1 fun aw haw => hw aw (List.mem_cons_of_mem _ haw)
    exact ⟨mwf, .cons hwb h1, h2⟩

/-- One machine write of a byte outside `R`, replayed on flat memory. -/
theorem write_flat {R : Nat → Prop} {m : DataMem} {fmem : Flat.FMem} {a₀ : Nat} {v : BitVec 8}
    (hr : MemRel R fmem m) (hs : (byte m a₀).isSome) (hR0 : ¬ R a₀) :
    ∃ f₁, Flat.writeBytes fmem a₀ [v] = some f₁ ∧
      MemRel R f₁ (m.insert (BitVec.ofNat 64 a₀) (UInt8.ofBitVec v)) := by
  have hlt := byte_isSome_lt hs
  have hf0 : (fmem a₀).isSome := by rw [← (hr a₀).1]; exact hs
  refine ⟨fun j => if a₀ ≤ j ∧ j < a₀ + [v].length then [v][j - a₀]? else fmem j, ?_, ?_⟩
  · unfold Flat.writeBytes
    rw [ite_t (by simpa using hf0)]
  · intro b
    rw [byte_insert m hlt v b]
    by_cases hb : b = a₀
    · subst hb; simp
    · rw [ite_f hb]; dsimp only; rw [ite_f (by simp; omega)]; exact hr b

/-- A machine response that touches a byte of `R` is a flat contract
violation: the flat machine makes the same reads and writes up to the
first access to `R`. -/
theorem envBadAccess_flat {R : Nat → Prop} {fmem : Flat.FMem} {m mw : DataMem} {r : Reads} {w : Writes}
    (hrel : MemRel R fmem m) (hrd : X64.ReadsOK m r) (hw : X64.ApplyWrites m w mw)
    (hT : Flat.EnvTouches R r w) : Flat.EnvBadAccess R fmem r w := by
  induction r with
  | nil =>
    rcases hT with ⟨_, h, _⟩ | ⟨aw, haw, hRa⟩
    · cases h
    · clear hrd
      induction hw generalizing fmem with
      | nil => cases haw
      | @cons m a₀ v w m' hs _ ih =>
        by_cases hR0 : R a₀
        · exact .writeBad hR0
        · obtain ⟨f₁, hwb, hr₁⟩ := write_flat (v := v) hrel hs hR0
          rcases List.mem_cons.1 haw with rfl | haw
          · exact absurd hRa hR0
          · exact .write hR0 hwb (ih hr₁ haw)
  | cons av r ih =>
    obtain ⟨a, v⟩ := av
    by_cases hRa : R a
    · exact .readBad hRa
    · have hv : fmem a = some v := by
        rw [← (hrel a).2 hRa]; exact hrd (a, v) (List.mem_cons_self ..)
      refine .read hRa hv (ih (fun x hx => hrd x (List.mem_cons_of_mem _ hx)) ?_)
      rcases hT with ⟨av, h, hR⟩ | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd hR hRa
        · exact Or.inl ⟨av, h, hR⟩
      · exact Or.inr h

/-- What the environment's return gives the flat side: its reads are
possible there, its writes can be replayed, and a flat memory after the
environment's run agrees with the machine's outside `R'` (the bytes
reserved afterwards). -/
theorem env_flat {I : Image} {R R' : Nat → Prop} {fmem : Flat.FMem} {m m' : DataMem} {r : Reads} {w : Writes}
    {B sp : Nat} (hrel : MemRel R fmem m) (hnt : ¬ Flat.EnvTouches R r w) (hrd : X64.ReadsOK m r)
    (henv : X64.EnvMem I B m w m') (hB : B ≤ sp)
    (hR : ∀ a, R a → ¬ R' a → ¬ (I.stackLo ≤ a ∧ a < sp) → byte m a = none) :
    Flat.ReadsOK fmem r ∧ (∀ a, (byte m' a).isSome = (byte m a).isSome) ∧
      (∀ a, ¬ (I.stackLo ≤ a ∧ a < B) → (∀ aw ∈ w, aw.1 ≠ a) → byte m' a = byte m a) ∧
      ∃ mwf, Flat.ApplyWrites fmem w mwf ∧ ∀ mf', Flat.EnvMem I.stackLo sp fmem mwf mf' →
        (∀ a, I.stackLo ≤ a → a < sp → mf' a = byte m' a) → MemRel R' mf' m' := by
  have hnr : ∀ av ∈ r, ¬ R av.1 := fun av h hr => hnt (Or.inl ⟨av, h, hr⟩)
  have hnw : ∀ aw ∈ w, ¬ R aw.1 := fun aw h hr => hnt (Or.inr ⟨aw, h, hr⟩)
  obtain ⟨mw, hmw, hm'⟩ := henv
  have hk := applyWrites_keep hmw
  have hmap : ∀ a, (byte m' a).isSome = (byte m a).isSome := fun a => by
    by_cases ha : I.stackLo ≤ a ∧ a < B
    · rw [(hm' a).2 ha, (hk a).1]
    · rw [(hm' a).1 ha, (hk a).1]
  refine ⟨fun av h => ?_, hmap, fun a ha hw => by rw [(hm' a).1 ha, (hk a).2 hw], ?_⟩
  · rw [← (hrel av.1).2 (hnr av h)]; exact hrd av h
  obtain ⟨mwf, h1, h2⟩ := applyWrites_flat hmw hrel hnw
  refine ⟨mwf, h1, fun mf' hef hin a => ?_⟩
  by_cases hin' : I.stackLo ≤ a ∧ a < sp
  · rw [hin a hin'.1 hin'.2]
    refine ⟨rfl, fun _ => rfl⟩
  · have hout : ¬ (I.stackLo ≤ a ∧ a < B) := fun ⟨h1, h2⟩ => hin' ⟨h1, by omega⟩
    rw [(hef a).2 hin', (hm' a).1 hout]
    refine ⟨(h2 a).1, fun hR'a => ?_⟩
    by_cases hRa : R a
    · have hn := hR a hRa hR'a hin'
      have e1 : byte mw a = none := by
        have := (hk a).1; rw [hn] at this
        cases hb : byte mw a with
        | none => rfl
        | some => rw [hb] at this; cases this
      have e2 : mwf a = none := by
        have := (h2 a).1; rw [e1] at this
        cases hb : mwf a with
        | none => rfl
        | some => rw [hb] at this; cases this
      rw [e1, e2]
    · exact (h2 a).2 hRa

/-- The flat memory after the environment had control: the machine's
bytes in the free stack, the replayed writes elsewhere. -/
def envFlat (lo sp : Nat) (mwf : Flat.FMem) (m' : DataMem) : Flat.FMem :=
  fun a => if lo ≤ a ∧ a < sp then byte m' a else mwf a

theorem envFlat_envMem {lo sp : Nat} {fmem mwf : Flat.FMem} {m m' : DataMem} {R : Nat → Prop}
    (hrel : MemRel R fmem m) (hmap : ∀ a, (byte m' a).isSome = (byte m a).isSome) :
    Flat.EnvMem lo sp fmem mwf (envFlat lo sp mwf m') := by
  intro a
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · simp only [envFlat, ite_t ha]; rw [hmap, (hrel a).1]
  · simp only [envFlat, ite_f ha]

theorem envFlat_in {lo sp : Nat} {mwf : Flat.FMem} {m' : DataMem} :
    ∀ a, lo ≤ a → a < sp → envFlat lo sp mwf m' a = byte m' a := fun a h1 h2 => by
  simp only [envFlat, ite_t (And.intro h1 h2)]

end VerifiedCC.Spike.CodegenProof
