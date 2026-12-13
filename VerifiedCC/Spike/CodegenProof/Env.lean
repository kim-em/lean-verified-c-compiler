/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Sim

/-!
# Codegen proof: the environment's memory

When the environment hands control back, its accesses avoid the reserved
bytes (otherwise the source goes wrong). The flat machine can then make the
same use of the free stack and replay the machine's accesses in order, and
the flat memory after the environment had control agrees with the
machine's outside the bytes reserved afterwards.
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

/-- The machine's accesses keep the mapping, and the bytes they do not touch. -/
theorem accesses_keep {m mw : DataMem} {acc : List Access} (h : X64.Accesses m acc mw) :
    ∀ a, (byte mw a).isSome = (byte m a).isSome ∧ ((∀ x ∈ acc, x.addr ≠ a) → byte mw a = byte m a) := by
  induction h with
  | nil => exact fun a => ⟨rfl, fun _ => rfl⟩
  | @read m a₀ v acc m' _ _ ih =>
    intro a
    exact ⟨(ih a).1, fun hw => (ih a).2 fun x hx => hw x (List.mem_cons_of_mem _ hx)⟩
  | @write m a₀ v acc m' hs _ ih =>
    intro a
    have hlt := byte_isSome_lt hs
    obtain ⟨i1, i2⟩ := ih a
    rw [byte_insert m hlt v a] at i1 i2
    refine ⟨?_, fun hw => ?_⟩
    · rw [i1]; by_cases ha : a = a₀
      · subst ha; rw [ite_t rfl]; exact hs.symm
      · rw [ite_f ha]
    · have ha : a ≠ a₀ := fun e => hw (.write a₀ v) (List.mem_cons_self ..) e.symm
      rw [i2 fun x hx => hw x (List.mem_cons_of_mem _ hx), ite_f ha]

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

/-- Replaying the machine's accesses on flat memory. -/
theorem accesses_flat {R : Nat → Prop} {m mw : DataMem} {acc : List Access} (h : X64.Accesses m acc mw) :
    ∀ {fmem : Flat.FMem}, MemRel R fmem m → (∀ x ∈ acc, ¬ R x.addr) →
      ∃ f', Flat.EnvAccesses fmem acc f' ∧ MemRel R f' mw := by
  induction h with
  | nil => exact fun hr _ => ⟨_, .nil, hr⟩
  | @read m a₀ v acc m' hv _ ih =>
    intro fmem hr hw
    have hR0 : ¬ R a₀ := hw (.read a₀ v) (List.mem_cons_self ..)
    obtain ⟨f', h1, h2⟩ := ih hr fun x hx => hw x (List.mem_cons_of_mem _ hx)
    exact ⟨f', .read (by rw [← (hr a₀).2 hR0]; exact hv) h1, h2⟩
  | @write m a₀ v acc m' hs _ ih =>
    intro fmem hr hw
    have hR0 : ¬ R a₀ := hw (.write a₀ v) (List.mem_cons_self ..)
    obtain ⟨f₁, hwb, hr₁⟩ := write_flat (v := v) hr hs hR0
    obtain ⟨f', h1, h2⟩ := ih hr₁ fun x hx => hw x (List.mem_cons_of_mem _ hx)
    exact ⟨f', .write hwb h1, h2⟩

/-- A machine response that touches a byte of `R` is a flat contract
violation: the flat machine makes the same accesses up to the first access
to `R` (its memory agrees with the machine's outside `S ⊆ R`). -/
theorem envBadAccess_flat {R S : Nat → Prop} (hSR : ∀ a, S a → R a) {m mw : DataMem} {acc : List Access}
    (hacc : X64.Accesses m acc mw) :
    ∀ {fmem : Flat.FMem}, MemRel S fmem m → Flat.EnvTouches R acc → Flat.EnvBadAccess R fmem acc := by
  induction hacc with
  | nil => exact fun _ ⟨_, h, _⟩ => by cases h
  | @read m a₀ v acc m' hv _ ih =>
    intro fmem hrel hT
    by_cases hRa : R a₀
    · exact .readBad hRa
    · have hfv : fmem a₀ = some v := by rw [← (hrel a₀).2 (fun h => hRa (hSR _ h))]; exact hv
      refine .read hRa hfv (ih hrel ?_)
      obtain ⟨x, hx, hRx⟩ := hT
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hRx hRa
      · exact ⟨x, hx, hRx⟩
  | @write m a₀ v acc m' hs _ ih =>
    intro fmem hrel hT
    by_cases hRa : R a₀
    · exact .writeBad hRa
    · obtain ⟨f₁, hwb, hr₁⟩ := write_flat (v := v) hrel hs (fun h => hRa (hSR _ h))
      refine .write hRa hwb (ih hr₁ ?_)
      obtain ⟨x, hx, hRx⟩ := hT
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hRx hRa
      · exact ⟨x, hx, hRx⟩

/-- The flat memory after the environment's use of the free stack `[lo, sp)`:
the machine's bytes there, the old flat bytes elsewhere. -/
def envHavoc (lo sp : Nat) (fmem : Flat.FMem) (mh : DataMem) : Flat.FMem :=
  fun a => if lo ≤ a ∧ a < sp then byte mh a else fmem a

/-- The machine's use of the free stack below `B ≤ sp` is matched on flat
memory, which then agrees with the machine's everywhere except at the
bytes of `R` outside the flat free stack. -/
theorem envHavoc_rel {R : Nat → Prop} {lo B sp : Nat} {fmem : Flat.FMem} {m mh : DataMem}
    (hrel : MemRel R fmem m) (hB : B ≤ sp)
    (hh : ∀ a, (¬ (lo ≤ a ∧ a < B) → byte mh a = byte m a) ∧ (lo ≤ a ∧ a < B → (byte mh a).isSome = (byte m a).isSome)) :
    Flat.EnvMem lo sp fmem (envHavoc lo sp fmem mh) ∧
      MemRel (fun a => R a ∧ ¬ (lo ≤ a ∧ a < sp)) (envHavoc lo sp fmem mh) mh := by
  have hdom : ∀ a, (byte mh a).isSome = (byte m a).isSome := fun a => by
    by_cases ha : lo ≤ a ∧ a < B
    · exact (hh a).2 ha
    · rw [(hh a).1 ha]
  refine ⟨fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun a => ?_⟩
  · simp only [envHavoc, ite_t ha]; rw [hdom, (hrel a).1]
  · simp only [envHavoc, ite_f ha]
  · by_cases ha : lo ≤ a ∧ a < sp
    · simp only [envHavoc, ite_t ha]; exact ⟨trivial, fun _ => trivial⟩
    · simp only [envHavoc, ite_f ha]
      have hout : ¬ (lo ≤ a ∧ a < B) := fun ⟨h1, h2⟩ => ha ⟨h1, by omega⟩
      rw [(hh a).1 hout]
      exact ⟨(hrel a).1, fun hS => (hrel a).2 fun hR => hS ⟨hR, ha⟩⟩

/-- A machine response that touches `R₀` is a flat contract violation,
where the flat memory agrees with the machine's outside `R`, and the bytes
of `R` outside the flat free stack are in `R₀`. -/
theorem env_flat_bad {I : Image} {R R₀ : Nat → Prop} {fmem : Flat.FMem} {m m' : DataMem} {acc : List Access}
    {B sp : Nat} (hrel : MemRel R fmem m) (henv : X64.EnvMem I B m acc m') (hB : B ≤ sp)
    (hsub : ∀ a, R a → ¬ (I.stackLo ≤ a ∧ a < sp) → R₀ a) (hT : Flat.EnvTouches R₀ acc) :
    ∃ fh, Flat.EnvMem I.stackLo sp fmem fh ∧ Flat.EnvBadAccess R₀ fh acc := by
  obtain ⟨mh, hh, hacc⟩ := henv
  obtain ⟨hem, hrel'⟩ := envHavoc_rel hrel hB hh
  exact ⟨_, hem, envBadAccess_flat (fun a h => hsub a h.1 h.2) hacc hrel' hT⟩

/-- What the environment's return gives the flat side: the mapping is kept,
bytes outside the machine's free stack that no access touches keep their
values, and the flat machine can make the same use of the free stack and
the same accesses, ending in a memory that agrees with the machine's
outside `R'` (the bytes reserved afterwards). The flat memory agrees with
the machine's outside `R`, and the response touches no byte of `R₀`, which
holds the bytes of `R` outside the flat free stack. -/
theorem env_flat {I : Image} {R R₀ R' : Nat → Prop} {fmem : Flat.FMem} {m m' : DataMem} {acc : List Access}
    {B sp : Nat} (hrel : MemRel R fmem m) (hsub : ∀ a, R a → ¬ (I.stackLo ≤ a ∧ a < sp) → R₀ a)
    (hnt : ¬ Flat.EnvTouches R₀ acc)
    (henv : X64.EnvMem I B m acc m') (hB : B ≤ sp)
    (hR : ∀ a, R a → ¬ R' a → ¬ (I.stackLo ≤ a ∧ a < sp) → byte m a = none) :
    (∀ a, (byte m' a).isSome = (byte m a).isSome) ∧
      (∀ a, ¬ (I.stackLo ≤ a ∧ a < B) → (∀ x ∈ acc, x.addr ≠ a) → byte m' a = byte m a) ∧
      ∃ fh f', Flat.EnvMem I.stackLo sp fmem fh ∧ Flat.EnvAccesses fh acc f' ∧ MemRel R' f' m' := by
  obtain ⟨mh, hh, hacc⟩ := henv
  have hk := accesses_keep hacc
  have hdom : ∀ a, (byte mh a).isSome = (byte m a).isSome := fun a => by
    by_cases ha : I.stackLo ≤ a ∧ a < B
    · exact (hh a).2 ha
    · rw [(hh a).1 ha]
  have hmap : ∀ a, (byte m' a).isSome = (byte m a).isSome := fun a => (hk a).1.trans (hdom a)
  refine ⟨hmap, fun a ha hw => by rw [(hk a).2 hw, (hh a).1 ha], ?_⟩
  obtain ⟨hem, hrel'⟩ := envHavoc_rel hrel hB hh
  obtain ⟨f', h1, h2⟩ := accesses_flat hacc hrel' fun x hx hS => hnt ⟨x, hx, hsub _ hS.1 hS.2⟩
  refine ⟨_, f', hem, h1, fun a => ⟨(h2 a).1, fun hR'a => ?_⟩⟩
  by_cases hS : R a ∧ ¬ (I.stackLo ≤ a ∧ a < sp)
  · have hn := hR a hS.1 hR'a hS.2
    have e1 : byte m' a = none := by
      have := hmap a; rw [hn] at this
      cases hb : byte m' a with
      | none => rfl
      | some => rw [hb] at this; cases this
    have e2 : f' a = none := by
      have := (h2 a).1; rw [e1] at this
      cases hb : f' a with
      | none => rfl
      | some => rw [hb] at this; cases this
    rw [e1, e2]
  · exact (h2 a).2 hS

end VerifiedCC.Spike.CodegenProof
