/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Steps
import VerifiedCC.Spike.Flat

/-!
# Codegen proof: frames and expressions

`Slots c env d`: in machine data `d`, the variable slots of the frame
described by `c` (relative to `rsp`) hold `env`, and the temporaries are
mapped. `MemKeeps lo hi m m'`: `m'` maps the same bytes as `m` and agrees
with it outside `[lo, hi)`.

The expression lemma: the code `expr c d e` runs to its end with `rax`
holding `evalExpr env e`, changing only `rax`, `rcx`, the flags and the
temporaries from `d` on.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-! ### Bytes -/

theorem readBytes_byte {m : Nat → Option (BitVec 8)} {a n : Nat} {bs : List (BitVec 8)}
    (h : Flat.readBytes m a n = some bs) {i : Nat} (hi : i < n) : (m (a + i)).isSome := by
  have := (mapM_range_some n bs h).2 i hi
  rw [this, List.getElem?_eq_getElem (by rw [(mapM_range_some n bs h).1]; exact hi)]; rfl

theorem readBytes_isSome {m : Nat → Option (BitVec 8)} {a n : Nat}
    (h : ∀ i, i < n → (m (a + i)).isSome) : (Flat.readBytes m a n).isSome := by
  cases hr : Flat.readBytes m a n with
  | some => rfl
  | none =>
    obtain ⟨k, hk, hb⟩ := mapM_range_none n hr
    have := h k hk; rw [hb] at this; cases this

theorem readBytes_congr {m m' : Nat → Option (BitVec 8)} {a n : Nat}
    (h : ∀ i, i < n → m' (a + i) = m (a + i)) : Flat.readBytes m' a n = Flat.readBytes m a n := by
  cases hr : Flat.readBytes m a n with
  | some bs =>
    obtain ⟨hl, hk⟩ := mapM_range_some n bs hr
    exact mapM_range_of n bs hl fun i hi => (h i hi).trans (hk i hi)
  | none =>
    obtain ⟨k, hk, hb⟩ := mapM_range_none n hr
    exact mapM_none_of hk (by rw [h k hk]; exact hb)

theorem length_bytesOf (v : BitVec 64) : (Mem.bytesOf v).length = 8 := by simp [Mem.bytesOf]

theorem readBytes_storeInt8 (m : DataMem) (A : Nat) (v : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) :
    Flat.readBytes (byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 v.toInt)) A 8 = some (Mem.bytesOf v) := by
  refine mapM_range_of 8 _ (length_bytesOf v) fun i hi => ?_
  rw [byte_storeInt8 m A v hA, ite_t (by omega), Nat.add_sub_cancel_left]

/-- `m'` maps the same bytes as `m` and agrees with it outside `[lo, hi)`. -/
def MemKeeps (lo hi : Nat) (m m' : DataMem) : Prop :=
  ∀ a, (byte m' a).isSome = (byte m a).isSome ∧ (¬ (lo ≤ a ∧ a < hi) → byte m' a = byte m a)

theorem MemKeeps.refl (lo hi : Nat) (m : DataMem) : MemKeeps lo hi m m := fun _ => ⟨rfl, fun _ => rfl⟩

theorem MemKeeps.trans {lo hi : Nat} {m m' m'' : DataMem} (h : MemKeeps lo hi m m') (h' : MemKeeps lo hi m' m'') :
    MemKeeps lo hi m m'' :=
  fun a => ⟨(h' a).1.trans (h a).1, fun ha => ((h' a).2 ha).trans ((h a).2 ha)⟩

theorem MemKeeps.mono {lo hi lo' hi' : Nat} {m m' : DataMem} (h : MemKeeps lo hi m m') (hl : lo' ≤ lo)
    (hh : hi ≤ hi') : MemKeeps lo' hi' m m' :=
  fun a => ⟨(h a).1, fun ha => (h a).2 fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩⟩

theorem MemKeeps.store8 {lo hi A : Nat} {m : DataMem} {old : List (BitVec 8)} (v : BitVec 64)
    (hr : Flat.readBytes (byte m) A 8 = some old) (hA : A + 8 ≤ 2 ^ 64) (hlo : lo ≤ A) (hhi : A + 8 ≤ hi) :
    MemKeeps lo hi m (Mem.storeInt m (BitVec.ofNat 64 A) 8 v.toInt) := by
  intro a
  rw [byte_storeInt8 m A v hA]
  by_cases ha : A ≤ a ∧ a < A + 8
  · rw [ite_t ha]
    refine ⟨?_, fun h => absurd ⟨by omega, by omega⟩ h⟩
    have := readBytes_byte hr (i := a - A) (by omega)
    rw [show A + (a - A) = a by omega] at this
    rw [this, List.getElem?_eq_getElem (by rw [length_bytesOf]; omega)]; rfl
  · rw [ite_f ha]; exact ⟨rfl, fun _ => rfl⟩

theorem MemKeeps.readBytes {lo hi a n : Nat} {m m' : DataMem} (h : MemKeeps lo hi m m')
    (hd : a + n ≤ lo ∨ hi ≤ a) : Flat.readBytes (byte m') a n = Flat.readBytes (byte m) a n :=
  readBytes_congr fun i hi => (h (a + i)).2 fun ⟨h1, h2⟩ => by omega

theorem MemKeeps.readBytes_isSome {lo hi a n : Nat} {m m' : DataMem} (h : MemKeeps lo hi m m')
    (hs : (Flat.readBytes (byte m) a n).isSome) : (Flat.readBytes (byte m') a n).isSome := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hs
  exact CodegenProof.readBytes_isSome fun i hi => by rw [(h (a + i)).1]; exact readBytes_byte hbs hi

/-! ### Frames -/

theorem overhead_eq (fi : FrameInfo) : fi.overhead = 8 + 8 * (fi.slots.length + fi.temps) := rfl

theorem slotOff_eq (c : Ctx) {i : Nat} (hi : i < c.fi.slots.length + c.fi.temps) :
    c.slotOff i + 8 * i + 8 = 8 * (c.fi.slots.length + c.fi.temps) + c.depth := by
  simp only [Ctx.slotOff, overhead_eq]; omega

theorem tempOff_eq (c : Ctx) {j : Nat} (hj : j < c.fi.temps) :
    c.tempOff j + 8 * j + 8 = 8 * c.fi.temps + c.depth := by
  have := slotOff_eq c (i := c.fi.slots.length + j) (by omega)
  simp only [Ctx.tempOff]; omega

theorem varOff_ok {c : Ctx} {x : Var} {off : Nat} (h : c.varOff x = .ok off) :
    ∃ i, c.fi.slots.idxOf? x = some i ∧ off = c.slotOff i := by
  unfold Ctx.varOff at h
  split at h
  · rename_i i hi
    exact ⟨i, hi, by cases h; rfl⟩
  · cases h

theorem idxOf_lt {c : Ctx} {x : Var} {i : Nat} (h : c.fi.slots.idxOf? x = some i) : i < c.fi.slots.length :=
  (List.idxOf?_eq_some_iff.mp h).1

theorem idxOf_inj {c : Ctx} {x y : Var} {i : Nat} (hx : c.fi.slots.idxOf? x = some i)
    (hy : c.fi.slots.idxOf? y = some i) : x = y := by
  obtain ⟨_, h1, _⟩ := List.idxOf?_eq_some_iff.mp hx
  obtain ⟨_, h2, _⟩ := List.idxOf?_eq_some_iff.mp hy
  exact h1.symm.trans h2

/-- The frame's variable slots hold `env`; its temporaries are mapped. -/
structure Slots (c : Ctx) (env : Flat.FLocals) (d : MachineData) : Prop where
  pos : 0 < c.fi.temps
  fit : (d.regs.get64 .rsp).toNat + c.fi.overhead + c.depth ≤ 2 ^ 64
  var : ∀ i x, c.fi.slots.idxOf? x = some i →
    Flat.readBytes (byte d.dmem) ((d.regs.get64 .rsp).toNat + c.slotOff i) 8 = some (Mem.bytesOf (env x))
  temp : ∀ j, j < c.fi.temps → (Flat.readBytes (byte d.dmem) ((d.regs.get64 .rsp).toNat + c.tempOff j) 8).isSome

/-- Only the bytes of the temporaries from `dd` on changed:
`[rsp + depth, rsp + depth + 8 (temps - dd))`. -/
def TempKeeps (c : Ctx) (dd : Nat) (rsp : Nat) (m m' : DataMem) : Prop :=
  MemKeeps (rsp + c.depth) (rsp + c.depth + 8 * (c.fi.temps - dd)) m m'

theorem Slots.keep {c : Ctx} {env : Flat.FLocals} {d d' : MachineData} (h : Slots c env d)
    (hrsp : d'.regs.get64 .rsp = d.regs.get64 .rsp)
    (hm : TempKeeps c 0 (d.regs.get64 .rsp).toNat d.dmem d'.dmem) :
    Slots c env d' := by
  refine ⟨h.pos, hrsp ▸ h.fit, fun i x hx => ?_, fun j hj => ?_⟩
  · unfold TempKeeps at hm
    rw [hrsp, hm.readBytes ?_]
    · exact h.var i x hx
    · have hi : i < c.fi.slots.length := idxOf_lt hx
      right
      have h1 := slotOff_eq c (i := i) (by omega)
      omega
  · rw [hrsp]; exact hm.readBytes_isSome (h.temp j hj)

theorem Slots.store_temp {c : Ctx} {env : Flat.FLocals} {d : MachineData} (h : Slots c env d) {j : Nat}
    (hj : j < c.fi.temps) (v : BitVec 64) {old : List (BitVec 8)}
    (hr : Flat.readBytes (byte d.dmem) ((d.regs.get64 .rsp).toNat + c.tempOff j) 8 = some old) :
    TempKeeps c j (d.regs.get64 .rsp).toNat d.dmem
      (Mem.storeInt d.dmem (BitVec.ofNat 64 ((d.regs.get64 .rsp).toNat + c.tempOff j)) 8 v.toInt) := by
  have h1 := tempOff_eq c hj
  have hf := h.fit
  rw [overhead_eq] at hf
  exact MemKeeps.store8 v hr (by omega) (by omega) (by rw [Nat.mul_sub]; omega)

theorem TempKeeps.mono {c : Ctx} {j j' rsp : Nat} {m m' : DataMem} (h : TempKeeps c j rsp m m') (hj : j' ≤ j) :
    TempKeeps c j' rsp m m' :=
  MemKeeps.mono h (Nat.le_refl _) (by have := Nat.mul_le_mul_left 8 (Nat.sub_le_sub_left hj c.fi.temps); omega)

theorem TempKeeps.trans {c : Ctx} {j rsp : Nat} {m m' m'' : DataMem} (h : TempKeeps c j rsp m m')
    (h' : TempKeeps c j rsp m' m'') : TempKeeps c j rsp m m'' := MemKeeps.trans h h'

/-- Temporary `j` lies outside the region of the temporaries from `j + 1` on. -/
theorem TempKeeps.readBytes_temp {c : Ctx} {j rsp : Nat} {m m' : DataMem} (h : TempKeeps c (j + 1) rsp m m')
    (hj : j < c.fi.temps) :
    Flat.readBytes (byte m') (rsp + c.tempOff j) 8 = Flat.readBytes (byte m) (rsp + c.tempOff j) 8 := by
  have := tempOff_eq c hj
  exact MemKeeps.readBytes h (Or.inr (by rw [Nat.mul_sub]; omega))

end VerifiedCC.Spike.CodegenProof
