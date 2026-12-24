/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Ptr

/-!
# The memory bridge: loads, stores and the environment's operations

* Loads: whenever the source can load through a pointer, the flat
  machine can read the bytes at its target address, and the source can
  load a value related to the flat word they spell (`MemInv.load`).
* Stores: a source store and the flat write of the related word keep the
  invariant (`MemInv.store`), and the flat write is possible
  (`MemInv.store_write`).
* The environment: the flat environment's operations (`Flat.EnvOps`)
  are either a contract violation in the source (`Mem.EnvBadOps`) or the
  source's operations, keeping the invariant (`MemInv.envOps`). The flat
  machine checks only that an allocation avoids the units' memory (`O`);
  the source's other checks on allocations are discharged by `Covered`:
  every live block whose address has not been revealed lies in `O`.

Integer chunks and pointers; `_Bool` (`Chunk.bool`, whose loads are
undefined for non-value bytes) is not an `IR.Sty` and is not loaded by
`IR.Instr.load`. Ported from `Spike/Bridge/Access.lean`.
-/

namespace VerifiedCC.Bridge

open C Flat

/-! ### Flat memory -/

theorem writeBytes_eq {f f' : FMem} {a : Nat} {ws : List (BitVec 8)} (h : writeBytes f a ws = some f') :
    ∀ j, f' j = if a ≤ j ∧ j < a + ws.length then ws[j - a]? else f j := by
  unfold writeBytes at h
  split at h
  · cases h; intro j; rfl
  · cases h

theorem writeBytes_some {f : FMem} {a : Nat} {ws : List (BitVec 8)}
    (h : ∀ i < ws.length, (f (a + i)).isSome) : ∃ f', writeBytes f a ws = some f' := by
  unfold writeBytes
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · simp only [List.all_eq_true, List.mem_range]; exact h

theorem readBytes_spec {f : FMem} {a n : Nat} {ws : List (BitVec 8)} (h : readBytes f a n = some ws) :
    ∃ hl : ws.length = n, ∀ i (hi : i < n), f (a + i) = some (ws[i]'(hl ▸ hi)) := by
  obtain ⟨hl, hall⟩ := (mapM_eq_some_iff _ _ _).1 h
  simp only [List.length_range] at hl
  refine ⟨hl, fun i hi => ?_⟩
  have := hall i (by simpa using hi)
  simp only [List.getElem_range] at this
  exact this

theorem readBytes_some {f : FMem} {a n : Nat} (h : ∀ i < n, (f (a + i)).isSome) :
    ∃ ws, readBytes f a n = some ws :=
  mapM_some_of _ _ fun i hi => h i (List.mem_range.1 hi)

variable {ta : TA} {m : Mem} {f : FMem}

/-! ### Resolving pointers -/

theorem resolve_det {p : Ptr} {n al : Nat} {b b' : BlockId} {off off' : Nat}
    (h : Mem.Resolve m p n al b off) (h' : Mem.Resolve m p n al b' off') : b = b' ∧ off = off' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem MemInv.resolve (_hI : MemInv ta m f) {p : Ptr} {t n al : Nat} {b : BlockId} {off : Nat}
    (hp : PtrTgt ta m p t) (h : Mem.Resolve m p n al b off) :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ ta b = some a ∧
      off + n ≤ blk.size ∧ t = a + off := by
  cases h with
  | blk hb hal ho hoff _ =>
    obtain ⟨blk', a, hb', hta, -, rfl⟩ := hp
    rw [hb] at hb'; cases hb'
    exact ⟨_, a, hb, hal, ho, hta, hoff, rfl⟩
  | amb hb hal ho hn _ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    rw [hb] at hb₂; cases hb₂
    exact ⟨_, t, hb, hal, ho, hta, by omega, rfl⟩

namespace MemInv

/-- The bytes of a live object, as read by the flat machine, are related. -/
theorem read_rel (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a off n : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : off + n ≤ blk.size) {ws : List (BitVec 8)} (hread : readBytes f (a + off) n = some ws) :
    ∃ hl : ws.length = n, ∀ i (hi : i < n), ByteRel ta m (blk.contents (off + i)) (ws[i]'(hl ▸ hi)) := by
  obtain ⟨hl, hall⟩ := readBytes_spec hread
  refine ⟨hl, fun i hi => ?_⟩
  obtain ⟨w, hw, hr⟩ := hI.contents b blk a (off + i) hb hal ho hta (by omega)
  rw [← Nat.add_assoc, hall i hi] at hw
  cases hw; exact hr

theorem read_some (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a off n : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : off + n ≤ blk.size) : ∃ ws, readBytes f (a + off) n = some ws :=
  readBytes_some fun i hi => by
    obtain ⟨w, hw, -⟩ := hI.contents b blk a (off + i) hb hal ho hta (by omega)
    rw [Nat.add_assoc, hw]; rfl

/-! ### Decoding -/

theorem addrByte_eq {t j : Nat} {w : BitVec 8} (h : addrByte t j = some w) :
    (C.bytesOfInt 8 (t : Int)).getD j 0 = w := by
  rw [bytesOfInt_eq, List.getD_eq_getElem?_getD]
  have : BitVec.ofInt (8 * 8) (t : Int) = BitVec.ofNat 64 t := BitVec.ofInt_natCast _ _
  rw [this]
  unfold addrByte at h
  rw [h]; rfl

/-- A fragment's address (`Mem.fragAddr`, the block's recorded address,
alive or dead) is the target address. -/
theorem fragAddr_eq (hI : MemInv ta m f) {p : Ptr} {t x : Nat} (hp : PtrTgt ta m p t)
    (hx : m.fragAddr p = some x) : x = t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
    simp only [Mem.fragAddr, hb] at hx
    cases hadd : blk.addr with
    | none => rw [hadd] at hx; cases hx
    | some a' =>
      rw [hadd] at hx; simp at hx
      have := hI.revealed b blk a' hb hadd
      rw [hta] at this; cases this; omega
  | addr => exact hI.ptrAddr_eq hp hx
  | amb => exact hI.ptrAddr_eq hp hx

theorem intByte_eq (hI : MemInv ta m f) {x : AByte} {w v : BitVec 8} (hr : ByteRel ta m x w)
    (h : Mem.intByte m x = some v) : v = w := by
  cases x with
  | undef => simp [Mem.intByte] at h
  | int x => simp [Mem.intByte] at h; rw [← h]; exact hr.symm
  | frag p j =>
    obtain ⟨hj, t, ht, hw⟩ := hr
    unfold Mem.intByte at h
    cases hpa : m.fragAddr (m.norm p) with
    | none => simp [hpa] at h
    | some a =>
      simp [hpa] at h
      rw [← h, hI.fragAddr_eq ht.norm hpa]
      exact addrByte_eq hw

/-- A byte read as an integer byte stays related. -/
theorem intAByte_rel (hI : MemInv ta m f) {x : AByte} {w : BitVec 8} (hr : ByteRel ta m x w) :
    ByteRel ta m (Mem.intAByte m x) w := by
  unfold Mem.intAByte
  cases h : Mem.intByte m x with
  | none => trivial
  | some v => exact (hI.intByte_eq hr h).symm

theorem intBytes_eq (hI : MemInv ta m f) {xs : List AByte} {ws ints : List (BitVec 8)}
    (hl : ws.length = xs.length) (hr : ∀ i (hi : i < xs.length), ByteRel ta m xs[i] (ws[i]'(hl ▸ hi)))
    (h : Mem.intBytes m xs = some ints) : ints = ws := by
  obtain ⟨hl', hall⟩ := (mapM_eq_some_iff _ _ _).1 h
  apply List.ext_getElem (by omega)
  intro i h1 h2
  exact hI.intByte_eq (hr i (by omega)) (hall i (by omega))

end MemInv

theorem wholePtr_eq {xs : List AByte} {q : Ptr} (h : Mem.wholePtr xs = some q) :
    xs = (List.range 8).map (fun i => (.frag q i : AByte)) := by
  unfold Mem.wholePtr at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- A complex part's bytes read back from the bytes of the value (the
parts of `C.cplxOfBytes`). -/
theorem bytesOfInt_part {n : Nat} {xs : List (BitVec 8)} (h : xs.length = n) :
    C.bytesOfInt n (BitVec.ofNat (8 * n) (C.natOfBytes xs)).toNat = xs := by
  rw [bytesOfInt_eq, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact bytesOf_ofBytes h

/-- Related bytes and the flat word they spell. -/
theorem mixed_rel {xs : List AByte} {ws : List (BitVec 8)} {n : Nat} (hx : xs.length = n) (hw : ws.length = n)
    (hr : ∀ i (hi : i < n), ByteRel ta m (xs[i]'(hx ▸ hi)) (ws[i]'(hw ▸ hi))) :
    ValRel ta m (8 * n) (.mixed xs) (ofBytes (8 * n) ws) := by
  subst hx
  refine ⟨by omega, fun i hi => ?_⟩
  have e := bytesOf_ofBytes hw
  have : (bytesOf (ofBytes (8 * xs.length) ws) xs.length)[i]'(by simp [bytesOf]; exact hi) =
      ws[i]'(by omega) := by simp only [e]
  rw [this]; exact hr i hi

namespace MemInv

/-- Decoding: the source can decode the bytes of a live object to a
value related to the word the flat machine reads. -/
theorem decode (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {b : BlockId} {blk : Block} {a off : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : off + c.size ≤ blk.size)
    {ws : List (BitVec 8)} (hread : readBytes f (a + off) c.size = some ws) :
    ∃ m' v, Mem.Decode m c (Mem.getBytes blk off c.size) m' v ∧ MemInv ta m' f ∧
      MemExt ta ta m m' ∧ Keeps m m' ∧ ValRel ta m' (8 * c.size) v (ofBytes (8 * c.size) ws) := by
  obtain ⟨hl, hrel⟩ := hI.read_rel hb hal ho hta hoff hread
  have hxl : (Mem.getBytes blk off c.size).length = c.size := by simp [Mem.getBytes]
  have hxi : ∀ i (hi : i < (Mem.getBytes blk off c.size).length),
      (Mem.getBytes blk off c.size)[i] = blk.contents (off + i) := by
    intro i hi; simp [Mem.getBytes]
  have hrel' : ∀ i (hi : i < (Mem.getBytes blk off c.size).length),
      ByteRel ta m (Mem.getBytes blk off c.size)[i] (ws[i]'(by omega)) := by
    intro i hi; rw [hxi]; exact hrel i (by omega)
  have hwf : ∀ q j, (.frag q j : AByte) ∈ Mem.getBytes blk off c.size → ∃ t, PtrTgt ta m q t := by
    intro q j hq
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hq
    have := hrel' i hi; rw [he] at this
    obtain ⟨-, t, ht, -⟩ := this
    exact ⟨t, ht⟩
  -- A pointer-typed load reveals the fragments' blocks; any other load exposes them.
  obtain ⟨m₁, hef₁, hef₂, hI₁, hg₁⟩ : ∃ m₁, (c = .ptr ∨ c = .fnPtr → Mem.RevealFrags m (Mem.getBytes blk off c.size) m₁) ∧
      (c ≠ .ptr → c ≠ .fnPtr → Mem.ExposeFrags m (Mem.getBytes blk off c.size) m₁) ∧ MemInv ta m₁ f ∧ Grow m m₁ := by
    by_cases hc : c = .ptr ∨ c = .fnPtr
    · obtain ⟨m₁, h, hI₁, hg₁⟩ := MemInv.revealFrags_exists _ hI hwf
      exact ⟨m₁, fun _ => h, fun h' h'' => absurd hc (by rintro (h | h) <;> contradiction), hI₁, hg₁⟩
    · obtain ⟨m₁, h, hI₁, hg₁, -⟩ := MemInv.exposeFrags_exists _ hI hwf
      exact ⟨m₁, fun h' => absurd h' hc, fun _ _ => h, hI₁, hg₁⟩
  have hle₁ := hg₁.memExt ta
  -- Case: a pointer copied whole.
  by_cases hw : (c = .ptr ∨ c = .fnPtr) ∧ ∃ q, Mem.wholePtr (Mem.getBytes blk off c.size) = some q
  · obtain ⟨hc, q, hq⟩ := hw
    rcases hc with rfl | rfl
    all_goals
    refine ⟨m, .ptr q, by first | exact .ptrWhole hq | exact .fnWhole hq, hI, MemExt.refl ta m, Keeps.refl m, ?_⟩
    have hxs := wholePtr_eq hq
    have h0 := hrel' 0 (by simp [Chunk.size, Mem.getBytes])
    simp only [hxs, List.getElem_map, List.getElem_range] at h0
    obtain ⟨-, t₀, ht₀, -⟩ := h0
    refine ⟨t₀, ht₀, ?_⟩
    have hl8 : ws.length = 8 := hl
    have : ws = bytesOf (BitVec.ofNat 64 t₀) 8 := by
      apply List.ext_getElem (by rw [length_bytesOf, hl8])
      intro i h1 h2
      have hi := hrel' i (by rw [hxl]; show i < 8; omega)
      simp only [hxs, List.getElem_map, List.getElem_range] at hi
      obtain ⟨-, t', ht', he⟩ := hi
      have e := PtrTgt.unique ht₀ ht'
      subst e
      unfold addrByte at he
      rw [List.getElem?_eq_getElem h2] at he
      exact (Option.some.inj he).symm
    rw [this]
    exact ofBytes_bytesOf (n := 8) _
  cases hib : Mem.intBytes m₁ (Mem.getBytes blk off c.size) with
  | some ints =>
    have hints := hI₁.intBytes_eq (by omega) (fun i hi => hle₁.byteRel (hrel' i hi)) hib
    subst hints
    by_cases hc : c = .ptr
    · subst hc
      have hwn : Mem.wholePtr (Mem.getBytes blk off Chunk.ptr.size) = none := by
        cases h : Mem.wholePtr (Mem.getBytes blk off Chunk.ptr.size) with
        | none => rfl
        | some q => exact absurd ⟨.inl rfl, q, h⟩ hw
      obtain ⟨q, hq⟩ := hI₁.intToPtr_exists (BitVec.ofNat 64 (natOfBytes ints))
      refine ⟨m₁.bumpAmb, .ptr q, .ptrInts hwn (hef₁ (.inl rfl)) hib hq, hI₁.bumpAmb,
        hle₁.trans (MemExt.ofBlocks rfl), (Keeps.ofGrow hg₁).trans (Keeps.ofBlocks rfl), ?_⟩
      exact ⟨_, PtrTgt.congr rfl (hI₁.intToPtr_tgt hq), by apply BitVec.eq_of_toNat_eq; simp [ofBytes, Chunk.size]⟩
    by_cases hcf : c = .fnPtr
    · subst hcf
      have hwn : Mem.wholePtr (Mem.getBytes blk off Chunk.fnPtr.size) = none := by
        cases h : Mem.wholePtr (Mem.getBytes blk off Chunk.fnPtr.size) with
        | none => rfl
        | some q => exact absurd ⟨.inr rfl, q, h⟩ hw
      obtain ⟨q, hq⟩ := hI₁.intToFunPtr_exists (BitVec.ofNat 64 (natOfBytes ints))
      refine ⟨m₁, .ptr q, .fnInts hwn (hef₁ (.inr rfl)) hib hq, hI₁, hle₁, Keeps.ofGrow hg₁, ?_⟩
      exact ⟨_, hI₁.intToFunPtr_tgt hq, by apply BitVec.eq_of_toNat_eq; simp [ofBytes, Chunk.size]⟩
    · cases c with
      | bool => exact absurd rfl hcb
      | ptr => exact absurd rfl hc
      | fnPtr => exact absurd rfl hcf
      | flt g =>
        refine ⟨m₁, C.fltOfBytes g ints, .flt (hef₂ hc hcf) hib, hI₁, hle₁, Keeps.ofGrow hg₁, ?_⟩
        cases g <;> simp only [ValRel, C.fltOfBytes, ofBytes, Chunk.size, FFmt.bytes] <;>
          apply BitVec.eq_of_toNat_eq <;> simp
      | cplx g =>
        refine ⟨m₁, C.cplxOfBytes g ints, .cplx (hef₂ hc hcf) hib, hI₁, hle₁, Keeps.ofGrow hg₁, ?_⟩
        have hl' : ints.length = 2 * g.bytes := hl
        cases g <;> simp only [ValRel, C.cplxOfBytes] <;> congr 1 <;>
          rw [bytesOfInt_part (by simp [hl', FFmt.bytes]), bytesOfInt_part (by simp [hl', FFmt.bytes]),
            List.take_append_drop]
      | int n s =>
        refine ⟨m₁, .int (intOfBytes s ints), .int (hef₂ hc hcf) hib, hI₁, hle₁, Keeps.ofGrow hg₁, ?_⟩
        show ofBytes (8 * n) ints = BitVec.ofInt (8 * n) (intOfBytes s ints)
        have hl' : ints.length = n := hl
        subst hl'
        exact (ofInt_intOfBytes s ints).symm
  | none =>
    have hmix : ValRel ta m₁ (8 * c.size) (.mixed ((Mem.getBytes blk off c.size).map m₁.intAByte))
        (ofBytes (8 * c.size) ws) :=
      mixed_rel (by simp [Mem.getBytes]) hl fun i hi => by
        simp only [List.getElem_map]
        exact hI₁.intAByte_rel (hle₁.byteRel (hrel' i (by rw [hxl]; exact hi)))
    by_cases hcp : c = .ptr
    · subst hcp
      have hwn : Mem.wholePtr (Mem.getBytes blk off Chunk.ptr.size) = none := by
        cases h : Mem.wholePtr (Mem.getBytes blk off Chunk.ptr.size) with
        | none => rfl
        | some q => exact absurd ⟨.inl rfl, q, h⟩ hw
      exact ⟨m₁, _, .ptrIndet hwn (hef₁ (.inl rfl)) hib, hI₁, hle₁, Keeps.ofGrow hg₁, hmix⟩
    by_cases hcf : c = .fnPtr
    · subst hcf
      have hwn : Mem.wholePtr (Mem.getBytes blk off Chunk.fnPtr.size) = none := by
        cases h : Mem.wholePtr (Mem.getBytes blk off Chunk.fnPtr.size) with
        | none => rfl
        | some q => exact absurd ⟨.inr rfl, q, h⟩ hw
      exact ⟨m₁, _, .fnIndet hwn (hef₁ (.inr rfl)) hib, hI₁, hle₁, Keeps.ofGrow hg₁, hmix⟩
    · refine ⟨m₁, _, .indet hcp hcf (hef₂ hcp hcf) hib, hI₁, hle₁, Keeps.ofGrow hg₁, ?_⟩
      by_cases hc : c.isByte = true
      · simp only [hc, ↓reduceIte]; trivial
      · simp only [hc]; exact hmix

/-- `load`, from the access's resolution and block alone. -/
theorem load_res (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {t : Nat}
    (hp : PtrTgt ta m p t) {b : BlockId} {off : Nat} {blk : Block}
    (hR : m.Resolve (m.norm p) c.size al b off) (hb : m.blocks b = some blk) :
    ∃ ws, readBytes f t c.size = some ws ∧
      ∃ m' v, Mem.Load m c al p b off m' v ∧ MemInv ta m' f ∧ MemExt ta ta m m' ∧ Keeps m m' ∧
        ValRel ta m' (8 * c.size) v (ofBytes (8 * c.size) ws) := by
  obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
  rw [hb] at hb'; cases hb'
  obtain ⟨ws, hread⟩ := hI.read_some hb hal ho hta hoff
  have hIc : MemInv ta (m.commit p true) f := hI.commit p true
  obtain ⟨m', v, hD', hI', hle, hk, hv⟩ := hIc.decode hcb (by simpa using hb) hal ho hta hoff hread
  exact ⟨ws, hread, m', v, .mk hR hb hD', hI', (MemExt.ofBlocks (by simp)).trans hle,
    (Keeps.ofBlocks (by simp)).trans hk, hv⟩

/-- Loads: whenever the source can load, the flat machine can read the
bytes at the pointer's target address, and the source can load a value
related to the word they spell. -/
theorem load (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {t : Nat}
    (hp : PtrTgt ta m p t) {b : BlockId} {off : Nat} {m₀ : Mem} {v₀ : Val} (hL : Mem.Load m c al p b off m₀ v₀) :
    ∃ ws, readBytes f t c.size = some ws ∧
      ∃ m' v, Mem.Load m c al p b off m' v ∧ MemInv ta m' f ∧ MemExt ta ta m m' ∧ Keeps m m' ∧
        ValRel ta m' (8 * c.size) v (ofBytes (8 * c.size) ws) := by
  cases hL with
  | mk hR hb _ => exact hI.load_res hcb hp hR hb

end MemInv

/-! ### Stores -/

theorem encode_rel {c : Chunk} (hcb : c ≠ .bool) {v : Val} {w : BitVec (8 * c.size)} {bs : List AByte}
    (hv : ValRel ta m (8 * c.size) v w) (h : Mem.encode c v = some bs) :
    ∃ hl : bs.length = c.size, ∀ i (hi : i < bs.length),
      ByteRel ta m bs[i] ((bytesOf w c.size)[i]'(by rw [length_bytesOf]; omega)) := by
  cases v with
  | undef =>
    cases c <;> (try cases ‹FFmt›) <;> simp [Mem.encode] at h <;> subst h <;>
      exact ⟨by simp, fun i hi => by simp [ByteRel]⟩
  | int x =>
    have hv : w = BitVec.ofInt (8 * c.size) x := hv
    subst hv
    cases c with
    | bool => exact absurd rfl hcb
    | ptr => simp [Mem.encode] at h
    | fnPtr => simp [Mem.encode] at h
    | flt g => cases g <;> simp [Mem.encode] at h
    | cplx g => cases g <;> simp [Mem.encode] at h
    | int n s =>
      simp only [Mem.encode, Option.some.injEq] at h; subst h
      exact ⟨by simp [C.bytesOfInt, Chunk.size], fun i hi => by
        simp only [List.getElem_map, ByteRel]
        rfl⟩
  | ptr q =>
    obtain ⟨t, ht, rfl⟩ := hv
    cases c <;> (try cases ‹FFmt›) <;> simp [Mem.encode] at h
    all_goals
      subst h
      exact ⟨by simp [Chunk.size], fun i hi => by
        simp only [List.getElem_map, List.getElem_range, ByteRel]
        refine ⟨by simpa using hi, t, ht, ?_⟩
        unfold addrByte; simp [Chunk.size]⟩
  | mixed xs =>
    obtain ⟨hl8, hrel⟩ := hv
    have he : Mem.encode c (.mixed xs) = if xs.length = c.size then some xs else none := by
      cases c <;> (try cases ‹FFmt›) <;> rfl
    rw [he] at h
    split at h
    · rename_i hlen
      cases h
      refine ⟨hlen, fun i hi => ?_⟩
      have := hrel i hi
      have e : (bytesOf w bs.length)[i]'(by rw [length_bytesOf]; exact hi) =
          (bytesOf w c.size)[i]'(by rw [length_bytesOf]; omega) := by simp only [hlen]
      rwa [e] at this
    · cases h
  | void => cases c <;> (try cases ‹FFmt›) <;> simp [Mem.encode] at h
  | f32 x =>
    have hv : w = BitVec.ofInt (8 * c.size) (x.toNat : Int) := by rw [BitVec.ofInt_natCast]; exact hv
    subst hv
    cases c <;> (try cases ‹FFmt›) <;> simp [Mem.encode] at h
    subst h
    exact ⟨by simp [C.bytesOfInt, Chunk.size, FFmt.bytes], fun i hi => by
      simp only [List.getElem_map, ByteRel]
      rfl⟩
  | f64 x =>
    have hv : w = BitVec.ofInt (8 * c.size) (x.toNat : Int) := by rw [BitVec.ofInt_natCast]; exact hv
    subst hv
    cases c <;> (try cases ‹FFmt›) <;> simp [Mem.encode] at h
    subst h
    exact ⟨by simp [C.bytesOfInt, Chunk.size, FFmt.bytes], fun i hi => by
      simp only [List.getElem_map, ByteRel]
      rfl⟩
  | c32 x y =>
    cases c <;> (try cases ‹FFmt›) <;> simp only [Mem.encode, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hlen : (C.bytesOfInt 4 x.toNat ++ C.bytesOfInt 4 y.toNat).length = (Chunk.cplx .f32).size := by
      simp [C.bytesOfInt, Chunk.size, FFmt.bytes]
    have hv' : w = ofBytes (8 * (Chunk.cplx .f32).size) (C.bytesOfInt 4 x.toNat ++ C.bytesOfInt 4 y.toNat) := hv
    subst hv'
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    simp only [List.getElem_map, ByteRel]
    exact List.getElem_of_eq (bytesOf_ofBytes hlen) _
  | c64 x y =>
    cases c <;> (try cases ‹FFmt›) <;> simp only [Mem.encode, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hlen : (C.bytesOfInt 8 x.toNat ++ C.bytesOfInt 8 y.toNat).length = (Chunk.cplx .f64).size := by
      simp [C.bytesOfInt, Chunk.size, FFmt.bytes]
    have hv' : w = ofBytes (8 * (Chunk.cplx .f64).size) (C.bytesOfInt 8 x.toNat ++ C.bytesOfInt 8 y.toNat) := hv
    subst hv'
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    simp only [List.getElem_map, ByteRel]
    exact List.getElem_of_eq (bytesOf_ofBytes hlen) _
  | agg _ => exact hv.elim

namespace MemInv

/-- Stores: the source store and the flat write of the related word keep
the invariant. -/
theorem store (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {t : Nat} {v : Val}
    {w : BitVec (8 * c.size)} {b : BlockId} {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t)
    (hv : ValRel ta m (8 * c.size) v w) (hS : Mem.Store m c al p v b off m') {f' : FMem}
    (hw : writeBytes f t (bytesOf w c.size) = some f') :
    MemInv ta m' f' ∧ MemExt ta ta m m' := by
  cases hS with
  | mk hR hb hwr henc =>
    rename_i blk bs
    obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    obtain ⟨hl, hrel⟩ := encode_rel hcb hv henc
    have hIc : MemInv ta (m.commit p true) f := hI.commit p true
    have hbc : (m.commit p true).blocks b = some blk := by simpa using hb
    have hlec : MemExt ta ta m (m.commit p true) := MemExt.ofBlocks (by simp)
    refine ⟨hIc.setBytes hbc hal ho hta (by rw [length_bytesOf, hl]) (by omega)
      (fun i hi => hlec.byteRel (hrel i hi)) (writeBytes_eq hw), hlec.trans ⟨fun _ _ => rfl, fun b' blk' h => ?_⟩⟩
    by_cases hbb : b' = b
    · subst hbb; rw [hbc] at h; cases h; exact ⟨Mem.setBytes blk off bs, by simp, rfl, id⟩
    · exact ⟨blk', by simp [hbb, h], rfl, id⟩

theorem store_write (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {t : Nat} {v : Val}
    {w : BitVec (8 * c.size)} {b : BlockId} {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t)
    (hv : ValRel ta m (8 * c.size) v w) (hS : Mem.Store m c al p v b off m') :
    ∃ f', writeBytes f t (bytesOf w c.size) = some f' := by
  cases hS with
  | mk hR hb hwr henc =>
    rename_i blk bs
    obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    obtain ⟨hl, -⟩ := encode_rel hcb hv henc
    refine writeBytes_some fun i hi => ?_
    rw [length_bytesOf] at hi
    obtain ⟨x, hx, -⟩ := hI.contents b blk a (off + i) hb hal ho hta (by omega)
    rw [← Nat.add_assoc] at hx; rw [hx]; rfl

/-- Initialisations, as stores (`Mem.Initialise` is `Mem.Store` without
the writability check). -/
theorem initialise (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {t : Nat} {v : Val}
    {w : BitVec (8 * c.size)} {b : BlockId} {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t)
    (hv : ValRel ta m (8 * c.size) v w) (hS : Mem.Initialise m c al p v b off m') {f' : FMem}
    (hw : writeBytes f t (bytesOf w c.size) = some f') :
    MemInv ta m' f' ∧ MemExt ta ta m m' := by
  cases hS with
  | mk hR hb henc =>
    rename_i blk bs
    obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    obtain ⟨hl, hrel⟩ := encode_rel hcb hv henc
    have hIc : MemInv ta (m.commit p true) f := hI.commit p true
    have hbc : (m.commit p true).blocks b = some blk := by simpa using hb
    have hlec : MemExt ta ta m (m.commit p true) := MemExt.ofBlocks (by simp)
    refine ⟨hIc.setBytes hbc hal ho hta (by rw [length_bytesOf, hl]) (by omega)
      (fun i hi => hlec.byteRel (hrel i hi)) (writeBytes_eq hw), hlec.trans ⟨fun _ _ => rfl, fun b' blk' h => ?_⟩⟩
    by_cases hbb : b' = b
    · subst hbb; rw [hbc] at h; cases h; exact ⟨Mem.setBytes blk off bs, by simp, rfl, id⟩
    · exact ⟨blk', by simp [hbb, h], rfl, id⟩

theorem initialise_write (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {t : Nat}
    {v : Val} {w : BitVec (8 * c.size)} {b : BlockId} {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t)
    (hv : ValRel ta m (8 * c.size) v w) (hS : Mem.Initialise m c al p v b off m') :
    ∃ f', writeBytes f t (bytesOf w c.size) = some f' := by
  cases hS with
  | mk hR hb henc =>
    rename_i blk bs
    obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    obtain ⟨hl, -⟩ := encode_rel hcb hv henc
    refine writeBytes_some fun i hi => ?_
    rw [length_bytesOf] at hi
    obtain ⟨x, hx, -⟩ := hI.contents b blk a (off + i) hb hal ho hta (by omega)
    rw [← Nat.add_assoc] at hx; rw [hx]; rfl

end MemInv

/-! ### The environment's operations -/

/-- Every live block whose address the source has not revealed lies, at
its target address, in `O` (the memory the units own). -/
def Covered (ta : TA) (m : Mem) (O : Nat → Prop) : Prop :=
  ∀ b blk a, m.blocks b = some blk → blk.alive = true → blk.addr = none → ta b = some a →
    ∀ i, i < blk.size → O (a + i)

theorem Covered.mono {O O' : Nat → Prop} (hc : Covered ta m O) (h : ∀ x, O x → O' x) : Covered ta m O' :=
  fun b blk a hb hal hadd hta i hi => h _ (hc b blk a hb hal hadd hta i hi)

theorem Covered.grow {O : Nat → Prop} {m' : Mem} (hc : Covered ta m O) (hg : Grow m m') : Covered ta m' O := by
  intro b blk' a h hal hadd hta i hi
  obtain ⟨blk, hb, addr, e, s, rfl, -, ha⟩ := hg.back h
  have : blk.addr = none := by
    cases h' : blk.addr with
    | none => rfl
    | some x => have := ha x h'; simp at hadd; rw [hadd] at this; cases this
  exact hc b blk a hb hal this hta i hi

namespace MemInv

theorem sharedAt (hI : MemInv ta m f) {a : Nat} {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt m a b blk base) : ta b = some base :=
  hI.revealed b blk base h.1 h.2.2.2.2.1

/-- A read of shared memory: the source can read the flat machine's
byte, exposing a live fragment's block at its target address, and take
the sharing closure again. -/
theorem readOK (hI : MemInv ta m f) {a : Nat} {v : BitVec 8} (hr : f a = some v)
    {b : BlockId} {blk : Block} {base : Nat} (he : Mem.SharedAt m a b blk base) :
    ∃ m', Mem.ReadOK m a v m' ∧ MemInv ta m' f ∧ Grow m m' := by
  obtain ⟨hb, hal, ho, -, -, h1, h2⟩ := id he
  obtain ⟨w, hw, hrel⟩ := hI.contents b blk base (a - base) hb hal ho (hI.sharedAt he) (by omega)
  rw [show base + (a - base) = a by omega, hr] at hw
  cases hw
  obtain ⟨m₁, hef, hI₁, hg₁, -⟩ := MemInv.exposeFrags_exists [blk.contents (a - base)] hI fun p j hp => by
    simp only [List.mem_singleton] at hp
    rw [← hp] at hrel
    obtain ⟨-, t, ht, -⟩ := hrel
    exact ⟨t, ht⟩
  obtain ⟨m', hc, hI', hg'⟩ := hI₁.exposeClosure_exists []
  refine ⟨m', ⟨b, blk, base, m₁, he, hef, ?_, hc⟩, hI', hg₁.trans hg'⟩
  cases hib : Mem.intByte m₁ (blk.contents (a - base)) with
  | none => exact Or.inr rfl
  | some v => exact Or.inl (by rw [hI₁.intByte_eq ((hg₁.memExt ta).byteRel hrel) hib])

/-- A write to shared memory, on both sides. -/
theorem envWrite (hI : MemInv ta m f) {a : Nat} {v : BitVec 8} {f₁ : FMem}
    (hw : writeBytes f a [v] = some f₁) {b : BlockId} {blk : Block} {base : Nat}
    (he : Mem.SharedAt m a b blk base) :
    MemInv ta (m.update b (Mem.setBytes blk (a - base) [.int v])) f₁ := by
  obtain ⟨hb, hal, ho, -, -, h1, h2⟩ := id he
  exact hI.setBytes (off := a - base) (bs := [.int v]) (ws := [v]) hb hal ho (hI.sharedAt he) rfl
    (by simp; omega) (fun i hi => by simp at hi; subst hi; simp [ByteRel])
    (by rw [show base + (a - base) = a by omega]; exact writeBytes_eq hw)

end MemInv

theorem memExt_update {b : BlockId} {blk x : Block} (hb : m.blocks b = some blk) (hs : x.size = blk.size)
    (he : blk.exposed = true → x.exposed = true) : MemExt ta ta m (m.update b x) :=
  ⟨fun _ _ => rfl, fun b' blk' h => by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h; exact ⟨x, by simp, hs, he⟩
    · exact ⟨blk', by simp [hbb, h], rfl, id⟩⟩

theorem Covered.update {O : Nat → Prop} (hc : Covered ta m O) {b : BlockId} {blk x : Block}
    (hb : m.blocks b = some blk) (hs : x.size = blk.size) (hal : x.alive = true → blk.alive = true)
    (ha : x.addr = none → blk.addr = none) : Covered ta (m.update b x) O := by
  intro b' blk' a h hl hadd hta i hi
  rcases MemInv.update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
  · exact hc b' blk a hb (hal hl) (ha hadd) hta i (hs ▸ hi)
  · exact hc b' blk' a h hl hadd hta i hi

theorem Covered.ext {O : Nat → Prop} {ta' : TA} (hc : Covered ta m O) (h : ∀ b, (m.blocks b).isSome → ta' b = ta b) :
    Covered ta' m O := by
  intro b blk a hb hal hadd hta i hi
  rw [h b (by simp [hb])] at hta
  exact hc b blk a hb hal hadd hta i hi

/-- The flat environment's operations, in order: the source either sees
a contract violation first, or makes the same operations, keeping the
invariant. -/
theorem MemInv.envOps {A R O W : Nat → Prop} (hI : MemInv ta m f) (hc : Covered ta m O) {ops : List EnvOp}
    {f' : FMem} (hops : Flat.EnvOps R O W f ops f') :
    Mem.EnvBadOps A m ops ∨
      ∃ ta' m', Mem.EnvOps A m ops m' ∧ MemInv ta' m' f' ∧ MemExt ta ta' m m' ∧ Covered ta' m' O := by
  induction hops generalizing ta m with
  | nil => exact Or.inr ⟨ta, m, .nil, hI, MemExt.refl ta m, hc⟩
  | @read f₀ f₁ a v ops _ hv _ ih =>
    by_cases hex : ∃ b blk base, Mem.SharedAt m a b blk base
    · obtain ⟨b, blk, base, he⟩ := hex
      obtain ⟨m₁, hok, hI₁, hg₁⟩ := hI.readOK hv he
      rcases ih hI₁ (hc.grow hg₁) with h | ⟨ta', m', haw, hI', hle, hc'⟩
      · exact Or.inl (.read hok h)
      · exact Or.inr ⟨ta', m', .read hok haw, hI', (hg₁.memExt ta).trans hle, hc'⟩
    · exact Or.inl (.readBad fun b blk base h => hex ⟨b, blk, base, h⟩)
  | @write f₀ f₁ f₂ a v ops _ _ hwb _ ih =>
    by_cases hex : ∃ b blk base, Mem.SharedAt m a b blk base ∧ blk.WritableBytes (a - base) 1
    · obtain ⟨b, blk, base, he, hwr⟩ := hex
      have hc₁ : Covered ta (m.update b (Mem.setBytes blk (a - base) [.int v])) O :=
        hc.update he.1 rfl id id
      rcases ih (hI.envWrite hwb he) hc₁ with h | ⟨ta', m', haw, hI', hle, hc'⟩
      · exact Or.inl (.write he hwr h)
      · exact Or.inr ⟨ta', m', .write he hwr haw, hI', (memExt_update (x := Mem.setBytes blk (a - base) [.int v]) he.1 rfl id).trans hle, hc'⟩
    · exact Or.inl (.writeBad fun b blk base h hw => hex ⟨b, blk, base, h, hw⟩)
  | @alloc f₀ f₁ x n ops hfree _ ih =>
    let m₀ := (m.alloc n 1 .unknown (.object true) .envHeap false).1
    have hblk₀ : m₀.blocks m.next = some (newBlock m n 1 .unknown (.object true) .envHeap false) := by
      simp [m₀, alloc_blocks]
    by_cases hok : 0 < n ∧ (∀ i, i < n → ¬ A (x + i)) ∧
        Mem.ValidAddr m₀ m.next (newBlock m n 1 .unknown (.object true) .envHeap false) x
    · obtain ⟨hn, hnA, hva⟩ := hok
      obtain ⟨-, hpos, hlt, hdis, -⟩ := id hva
      -- No live block meets the new one.
      have hclear : Clear ta m x (x + n) := by
        intro b blk a hb hal hta
        have hne := hI.ne_next hb
        cases hadd : blk.addr with
        | some a' =>
          have := hI.revealed b blk a' hb hadd
          rw [hta] at this; cases this
          have := hdis b blk a hne (by simp [m₀, alloc_blocks, hne, hb]) hadd
            (by simp [Mem.lifetimesOverlap, (hI.aliveIff b blk hb).1 hal])
          simp [newBlock] at this; omega
        | none =>
          have hcov := hc b blk a hb hal hadd hta
          have hpos' := hI.pos b blk hb
          apply Classical.byContradiction
          intro hno
          by_cases h1 : a ≤ x
          · exact (hfree 0 hn).1 (by
              have := hcov (x - a) (by omega); rwa [show a + (x - a) = x + 0 by omega] at this)
          · exact (hfree (a - x) (by omega)).1 (by
              have := hcov 0 hpos'; rwa [show a + 0 = x + (a - x) by omega] at this)
      have hI₀ : MemInv (extTa ta m.next x) m₀ f₀ :=
        hI.allocAt (n := n) (al := 1) (kind := .object true) (owner := .envHeap) hn (Nat.mod_one _) hpos hlt
          hclear fun i hi => (hfree i hi).2
      have hI₁ := hI₀.expose (b := m.next) (a := x) (sh := true) hblk₀ (by simp [extTa]) (fun _ => rfl)
      have hext₀ := hI.memExt_alloc x n 1 .unknown (.object true) .envHeap (rl := false)
      have hc₁ : Covered (extTa ta m.next x) (exposeM m₀ m.next (newBlock m n 1 .unknown (.object true) .envHeap false) x true) O := by
        intro b blk a h hal hadd hta i hi
        by_cases hbb : b = m.next
        · subst hbb; simp [exposeM] at h; subst h; simp at hadd
        · simp [exposeM, m₀, alloc_blocks, hbb] at h
          simp [extTa, hbb] at hta
          exact hc b blk a h hal hadd hta i hi
      rcases ih hI₁ hc₁ with h | ⟨ta', m', haw, hI', hle, hc'⟩
      · exact Or.inl (.alloc hn hnA hblk₀ hva hI₁.keepsBound h)
      · refine Or.inr ⟨ta', m', .alloc hn hnA hblk₀ hva hI₁.keepsBound haw, hI', ?_, hc'⟩
        exact (hext₀.trans (memExt_update (x := (newBlock m n 1 .unknown (.object true) .envHeap false).flags (some x) true true)
          hblk₀ rfl (by simp [newBlock]))).trans hle
    · refine Or.inl (.allocBad ?_)
      by_cases hn : n = 0
      · exact Or.inl hn
      · by_cases hnA : ∀ i, i < n → ¬ A (x + i)
        · refine Or.inr (Or.inr fun blk h hva => hok ⟨by omega, hnA, ?_⟩)
          rw [hblk₀] at h; cases h; exact hva.1
        · refine Or.inr (Or.inl (Classical.byContradiction fun hno => hnA fun i hi hAi => hno ⟨i, hi, hAi⟩))
  | @free f₀ f₁ x ops _ ih =>
    by_cases hex : ∃ b blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .envHeap ∧ blk.addr = some x
    · obtain ⟨b, blk, hb, hal, hown, hadd⟩ := hex
      have hc₁ : Covered ta (m.free b blk) O := by
        intro b' blk' a h hl hadd' hta i hi
        rw [free_blocks] at h
        by_cases hbb : b' = b
        · subst hbb; simp at h; subst h; simp at hl
        · simp [hbb] at h; exact hc b' blk' a h hl hadd' hta i hi
      rcases ih (hI.free hb hal) hc₁ with h | ⟨ta', m', haw, hI', hle, hc'⟩
      · exact Or.inl (.free hb hal hown hadd h)
      · exact Or.inr ⟨ta', m', .free hb hal hown hadd haw, hI', (memExt_free hb).trans hle, hc'⟩
    · exact Or.inl (.freeBad fun b blk hb hal hown hadd => hex ⟨b, blk, hb, hal, hown, hadd⟩)
  | output _ ih =>
    rcases ih hI hc with h | ⟨ta', m', haw, hI', hle, hc'⟩
    · exact Or.inl (.output h)
    · exact Or.inr ⟨ta', m', .output haw, hI', hle, hc'⟩
  | input _ ih =>
    rcases ih hI hc with h | ⟨ta', m', haw, hI', hle, hc'⟩
    · exact Or.inl (.input h)
    · exact Or.inr ⟨ta', m', .input haw, hI', hle, hc'⟩

end VerifiedCC.Bridge
