/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Ptr

/-!
# The memory bridge: loads, stores, and the environment's reads and writes

A source load or store resolves to a live block, whose bytes are mapped in
the flat memory and related to the abstract bytes; the source can decode
them to a value related to the flat machine's word. Environment accesses
inside exposed memory agree on both sides.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

variable {ta : TA} {lo top sp : Nat} {m : Mem} {f : FMem}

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

/-! ### Resolving pointers -/

theorem resolve_det {p : Ptr} {n : Nat} {b b' : BlockId} {off off' : Nat}
    (h : Mem.Resolve m p n b off) (h' : Mem.Resolve m p n b' off') : b = b' ∧ off = off' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem Inv.resolve (_hI : Inv ta lo top sp m f) {p : Ptr} {t n : Nat} {b : BlockId} {off : Nat}
    (hp : PtrTgt ta m p t) (h : Mem.Resolve m p n b off) :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ ta b = some a ∧ off + n ≤ blk.size ∧ t = a + off := by
  cases h with
  | blk hb hal hoff _ =>
    obtain ⟨blk', a, hb', hta, -, rfl⟩ := hp
    rw [hb] at hb'; cases hb'
    exact ⟨_, a, hb, hal, hta, hoff, rfl⟩
  | amb hb hal hn =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    rw [hb] at hb₂; cases hb₂
    exact ⟨_, t, hb, hal, hta, by omega, rfl⟩

/-- The bytes of a live block, as read by the flat machine, are related. -/
theorem Inv.read_rel (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a off n : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hta : ta b = some a) (hoff : off + n ≤ blk.size)
    {ws : List (BitVec 8)} (hread : readBytes f (a + off) n = some ws) :
    ∃ hl : ws.length = n, ∀ i (hi : i < n), ByteRel ta m (blk.contents (off + i)) (ws[i]'(hl ▸ hi)) := by
  obtain ⟨hl, hall⟩ := readBytes_spec hread
  refine ⟨hl, fun i hi => ?_⟩
  obtain ⟨w, hw, hr⟩ := hI.contents b blk a (off + i) hb hal hta (by omega)
  rw [← Nat.add_assoc, hall i hi] at hw
  cases hw; exact hr

theorem Inv.read_some (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a off n : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hta : ta b = some a) (hoff : off + n ≤ blk.size) :
    ∃ ws, readBytes f (a + off) n = some ws :=
  readBytes_some fun i hi => by
    obtain ⟨w, hw, -⟩ := hI.contents b blk a (off + i) hb hal hta (by omega)
    rw [Nat.add_assoc, hw]; rfl

/-! ### Decoding -/

theorem Inv.intByte_eq (hI : Inv ta lo top sp m f) {x : AByte} {w v : BitVec 8} (hr : ByteRel ta m x w)
    (h : Mem.intByte m x = some v) : v = w := by
  cases x with
  | undef => simp [Mem.intByte] at h
  | int x => simp [Mem.intByte] at h; rw [← h]; exact hr.symm
  | frag p j =>
    obtain ⟨hj, t, ht, hw⟩ := hr
    simp only [Mem.intByte] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hI.ptrAddr_eq ht.norm ha, List.getD_eq_getElem?_getD, hw]; rfl

theorem wholePtr_eq {xs : List AByte} {q : Ptr} (h : Mem.wholePtr xs = some q) :
    xs = (List.range 8).map (AByte.frag q) := by
  unfold Mem.wholePtr at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem Inv.intBytes_eq (hI : Inv ta lo top sp m f) {xs : List AByte} {ws ints : List (BitVec 8)}
    (hl : ws.length = xs.length) (hr : ∀ i (hi : i < xs.length), ByteRel ta m xs[i] (ws[i]'(hl ▸ hi)))
    (h : Mem.intBytes m xs = some ints) : ints = ws := by
  obtain ⟨hl', hall⟩ := (mapM_eq_some_iff _ _ _).1 h
  apply List.ext_getElem (by omega)
  intro i h1 h2
  exact hI.intByte_eq (hr i (by omega)) (hall i (by omega))

theorem decode_u8 {ws : List (BitVec 8)} (hl : ws.length = 1) : Flat.decode .u8 ws = Mem.ofBytes ws := by
  match ws, hl with
  | [w], _ => simp [Flat.decode, ofBytes_single]

/-- Decoding: whenever the source can decode the bytes of a live block, it
can decode them to a value related to the word the flat machine reads. -/
theorem Inv.decode (hI : Inv ta lo top sp m f) {c : Mem.Chunk} {b : BlockId} {blk : Block} {a off : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hta : ta b = some a) (hoff : off + c.size ≤ blk.size)
    {m₀ : Mem} {v₀ : Val} (hD : Mem.Decode m c (Mem.getBytes blk off c.size) m₀ v₀)
    {ws : List (BitVec 8)} (hread : readBytes f (a + off) c.size = some ws) :
    ∃ m' v, Mem.Decode m c (Mem.getBytes blk off c.size) m' v ∧ Inv ta lo top sp m' f ∧
      MemLe ta ta 0 m m' ∧ ValRel ta m' v (Flat.decode c ws) := by
  obtain ⟨hl, hrel⟩ := hI.read_rel hb hal hta hoff hread
  -- The bytes, as a list.
  have hxl : (Mem.getBytes blk off c.size).length = c.size := by simp [Mem.getBytes]
  have hxi : ∀ i (hi : i < (Mem.getBytes blk off c.size).length),
      (Mem.getBytes blk off c.size)[i] = blk.contents (off + i) := by
    intro i hi; simp [Mem.getBytes]
  have hrel' : ∀ i (hi : i < (Mem.getBytes blk off c.size).length),
      ByteRel ta m (Mem.getBytes blk off c.size)[i] (ws[i]'(by omega)) := by
    intro i hi; rw [hxi]; exact hrel i (by omega)
  have hwf : ∀ q j, AByte.frag q j ∈ Mem.getBytes blk off c.size → ∃ t, PtrTgt ta m q t := by
    intro q j hq
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hq
    have := hrel' i hi; rw [he] at this
    obtain ⟨-, t, ht, -⟩ := this
    exact ⟨t, ht⟩
  obtain ⟨m₁, hef, hI₁, hg₁, hrev⟩ := Inv.exposeFrags_exists _ hI hwf
  have hle₁ := hg₁.memLe ta 0
  -- Case: a pointer copied whole.
  by_cases hw : c = .ptr ∧ ∃ q, Mem.wholePtr (Mem.getBytes blk off c.size) = some q
  · obtain ⟨rfl, q, hq⟩ := hw
    refine ⟨m, .ptr q, .ptrWhole hq, hI, MemLe.refl ta 0 m, ?_⟩
    have hxs := wholePtr_eq hq
    have h0 := hrel' 0 (by simp [Mem.Chunk.size, Mem.getBytes])
    simp only [hxs, List.getElem_map, List.getElem_range] at h0
    obtain ⟨-, t₀, ht₀, -⟩ := h0
    refine ⟨t₀, ht₀, ?_⟩
    show Mem.ofBytes ws = _
    have hl8 : ws.length = 8 := hl
    have : ws = Mem.bytesOf (BitVec.ofNat 64 t₀) := by
      apply List.ext_getElem (by rw [length_bytesOf, hl8])
      intro i h1 h2
      have hi := hrel' i (by rw [hxl]; show i < 8; omega)
      simp only [hxs, List.getElem_map, List.getElem_range] at hi
      obtain ⟨-, t', ht', he⟩ := hi
      have e := ht₀.unique ht'
      subst e
      rw [List.getElem?_eq_getElem h2] at he
      exact (Option.some.inj he).symm
    rw [this, ofBytes_bytesOf]
  cases hib : Mem.intBytes m₁ (Mem.getBytes blk off c.size) with
  | some ints =>
    have hints := hI₁.intBytes_eq (by omega) (fun i hi => hle₁.byteRel (hrel' i hi)) hib
    subst hints
    by_cases hc : c = .ptr
    · subst hc
      have hwn : Mem.wholePtr (Mem.getBytes blk off Mem.Chunk.ptr.size) = none := by
        cases h : Mem.wholePtr (Mem.getBytes blk off Mem.Chunk.ptr.size) with
        | none => rfl
        | some q => exact absurd ⟨rfl, q, h⟩ hw
      obtain ⟨q, hq⟩ := hI₁.intToPtr_exists (Mem.ofBytes ints)
      refine ⟨m₁.bumpAmb, .ptr q, .ptrInts hwn hef hib hq, hI₁.congr rfl rfl rfl,
        hle₁.trans (MemLe.ofBlocks rfl), ?_⟩
      exact ⟨_, (hI₁.intToPtr_tgt hq).congr rfl, by simp [Flat.decode]⟩
    · refine ⟨m₁, .int (Mem.ofBytes ints), .int hc hef hib, hI₁, hle₁, ?_⟩
      show Flat.decode c ints = Mem.ofBytes ints
      cases c with
      | u8 => exact decode_u8 (by simpa [Mem.Chunk.size] using hl)
      | i64 => rfl
      | ptr => exact absurd rfl hc
  | none =>
    cases hwp : Mem.wholePtr (Mem.getBytes blk off c.size) with
    | none => exact ⟨m₁, .undef, .indet hwp hef hib, hI₁, hle₁, trivial⟩
    | some q =>
      exfalso
      have hc : c ≠ .ptr := fun hc => hw ⟨hc, q, hwp⟩
      have hxs := wholePtr_eq hwp
      -- The given decoding read the fragments as integers, so `q` is live.
      have hlive : Mem.LivePtr m (m.norm q) := by
        cases hD with
        | ptrWhole => exact absurd rfl hc
        | ptrInts => exact absurd rfl hc
        | indet hwn => rw [hwp] at hwn; cases hwn
        | int _ hef'' hib'' =>
          obtain ⟨hl'', hall⟩ := (mapM_eq_some_iff _ _ _).1 hib''
          have h0 := hall 0 (by rw [hxs]; simp)
          simp only [hxs, List.getElem_map, List.getElem_range, Mem.intByte] at h0
          obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h0
          have := ptrAddr_live hx
          rw [(exposeFrags_grow hef'').norm] at this
          exact ((exposeFrags_grow hef'').livePtr_iff _).1 this
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hrev q 0 (by rw [hxs]; simp) hlive)
      have : Mem.intBytes m₁ (Mem.getBytes blk off c.size) ≠ none := by
        obtain ⟨ints, h⟩ := mapM_some_of (Mem.intByte m₁) (Mem.getBytes blk off c.size) (by
          intro y hy
          rw [hxs] at hy
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
          simp [Mem.intByte, hx])
        simp [Mem.intBytes, h]
      exact this hib

/-- Loads: whenever the source can load, it can load a value related to the
word the flat machine reads. -/
theorem Inv.load (hI : Inv ta lo top sp m f) {c : Mem.Chunk} {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t)
    (hL : ∃ m' v, Mem.Load m c p m' v) {ws : List (BitVec 8)} (hread : readBytes f t c.size = some ws) :
    ∃ m' v, Mem.Load m c p m' v ∧ Inv ta lo top sp m' f ∧ MemLe ta ta 0 m m' ∧
      ValRel ta m' v (Flat.decode c ws) := by
  obtain ⟨m₀, v₀, hL⟩ := hL
  cases hL with
  | @mk b off blk _ _ hR hb hD =>
  obtain ⟨blk', a, hb', hal, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
  rw [hb] at hb'; cases hb'
  have hIc : Inv ta lo top sp (m.commit p true) f := hI.congr (by simp) (by simp) (by simp)
  obtain ⟨m', v, hD', hI', hle, hv⟩ :=
    hIc.decode (by simpa using hb) hal hta hoff hD hread
  exact ⟨m', v, .mk hR hb hD', hI', (MemLe.ofBlocks (by simp)).trans hle, hv⟩

theorem Inv.load_read (hI : Inv ta lo top sp m f) {c : Mem.Chunk} {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t)
    {m' : Mem} {v : Val} (hL : Mem.Load m c p m' v) : ∃ ws, readBytes f t c.size = some ws := by
  cases hL with
  | mk hR hb _ =>
    obtain ⟨blk', a, hb', hal, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    exact hI.read_some hb' hal hta hoff

/-! ### Stores -/

theorem encode_rel {v : Val} {w : BitVec 64} {c : Mem.Chunk} {bs : List AByte}
    (hv : ValRel ta m v w) (h : Mem.encode c v = some bs) :
    ∃ hl : (Flat.encode c w).length = bs.length, bs.length = c.size ∧
      ∀ i (hi : i < bs.length), ByteRel ta m bs[i] ((Flat.encode c w)[i]'(hl ▸ hi)) := by
  have hund : ∀ c : Mem.Chunk, (Flat.encode c w).length = c.size := by
    intro c; cases c <;> simp [Flat.encode, length_bytesOf, Mem.Chunk.size]
  cases v with
  | undef =>
    cases c <;> simp [Mem.encode] at h <;> subst h <;>
      exact ⟨by simp [hund], by simp, fun i hi => by simp [ByteRel]⟩
  | int x =>
    cases hv
    cases c <;> simp [Mem.encode] at h <;> subst h
    · exact ⟨by simp [Flat.encode], by simp [Mem.Chunk.size], fun i hi => by
        simp at hi; subst hi; simp [Flat.encode, ByteRel]⟩
    · exact ⟨by simp [Flat.encode, Mem.bytesOf], by simp [Mem.Chunk.size, Mem.bytesOf],
        fun i hi => by simp [Flat.encode, ByteRel]⟩
  | ptr q =>
    obtain ⟨t, ht, rfl⟩ := hv
    cases c <;> simp [Mem.encode] at h <;> subst h
    exact ⟨by simp [Flat.encode, length_bytesOf], by simp [Mem.Chunk.size],
      fun i hi => by
        simp only [List.getElem_map, List.getElem_range, ByteRel]
        exact ⟨by simpa using hi, t, ht, by simp [Flat.encode]⟩⟩

/-- Stores preserve the invariant. -/
theorem Inv.store (hI : Inv ta lo top sp m f) {c : Mem.Chunk} {p : Ptr} {t : Nat} {v : Val} {w : BitVec 64}
    {m' : Mem} (hp : PtrTgt ta m p t) (hv : ValRel ta m v w) (hS : Mem.Store m c p v m') {f' : FMem}
    (hw : writeBytes f t (Flat.encode c w) = some f') :
    Inv ta lo top sp m' f' ∧ ∀ lo', MemLe ta ta lo' m m' := by
  cases hS with
  | @mk b off blk bs hR hb henc =>
    obtain ⟨blk', a, hb', hal, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    obtain ⟨hl, hsz, hrel⟩ := encode_rel hv henc
    have hIc : Inv ta lo top sp (m.commit p true) f := hI.congr (by simp) (by simp) (by simp)
    have hbc : (m.commit p true).blocks b = some blk := by simpa using hb
    have hlec : ∀ lo', MemLe ta ta lo' m (m.commit p true) := fun _ => MemLe.ofBlocks (by simp)
    exact ⟨hIc.setBytes hbc hal hta hl (by omega) (fun i hi => (hlec 0).byteRel (hrel i hi)) (writeBytes_eq hw),
      fun lo' => (hlec lo').trans (Inv.memLe_setBytes hbc off bs lo')⟩

theorem Inv.store_write (hI : Inv ta lo top sp m f) {c : Mem.Chunk} {p : Ptr} {t : Nat} {v : Val}
    {w : BitVec 64} {m' : Mem} (hp : PtrTgt ta m p t) (hv : ValRel ta m v w) (hS : Mem.Store m c p v m') :
    ∃ f', writeBytes f t (Flat.encode c w) = some f' := by
  cases hS with
  | @mk b off blk bs hR hb henc =>
    obtain ⟨blk', a, hb', hal, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    obtain ⟨hl, hsz, -⟩ := encode_rel hv henc
    refine writeBytes_some fun i hi => ?_
    obtain ⟨x, hx, -⟩ := hI.contents b blk a (off + i) hb hal hta (by omega)
    rw [← Nat.add_assoc] at hx; rw [hx]; rfl

/-! ### The environment's accesses -/

theorem Inv.exposedAt (hI : Inv ta lo top sp m f) {a : Nat} {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.ExposedAt m a b blk base) : ta b = some base :=
  hI.revealed b blk base h.1 h.2.2.2.1

theorem Inv.readsOK (hI : Inv ta lo top sp m f) {r : Reads} (hr : Flat.ReadsOK f r) (hnb : ¬ Mem.ReadsBad m r) :
    Mem.ReadsOK m r := by
  intro av hav
  have : ∃ b blk base, Mem.ExposedAt m av.1 b blk base := by
    apply Classical.byContradiction; intro hne
    exact hnb ⟨av, hav, fun b blk base h => hne ⟨b, blk, base, h⟩⟩
  obtain ⟨b, blk, base, he⟩ := this
  refine ⟨b, blk, base, he, ?_⟩
  obtain ⟨hb, hal, -, -, h1, h2⟩ := id he
  obtain ⟨w, hw, hrel⟩ := hI.contents b blk base (av.1 - base) hb hal (hI.exposedAt he) (by omega)
  rw [show base + (av.1 - base) = av.1 by omega, hr av hav] at hw
  cases hw
  cases hib : Mem.intByte m (blk.contents (av.1 - base)) with
  | none => exact Or.inr rfl
  | some v => exact Or.inl (by rw [hI.intByte_eq hrel hib])

theorem Inv.applyWrites (hI : Inv ta lo top sp m f) {w : Writes} {m' : Mem} (hs : Mem.ApplyWrites m w m')
    {f' : FMem} (hf : Flat.ApplyWrites f w f') : Inv ta lo top sp m' f' ∧ ∀ lo', MemLe ta ta lo' m m' := by
  induction hs generalizing f with
  | nil => cases hf; exact ⟨hI, fun lo' => MemLe.refl _ _ _⟩
  | @cons m₀ m'' a v w b blk base he _ ih =>
    cases hf with
    | cons hw hf =>
      obtain ⟨hb, hal, -, -, h1, h2⟩ := id he
      have hI₁ := hI.setBytes (off := a - base) (bs := [.int v]) (ws := [v]) hb hal (hI.exposedAt he) rfl
        (by simp; omega) (fun i hi => by simp at hi; subst hi; simp [ByteRel])
        (by rw [show base + (a - base) = a by omega]; exact writeBytes_eq hw)
      obtain ⟨hI₂, hle⟩ := ih hI₁ hf
      exact ⟨hI₂, fun lo' => (Inv.memLe_setBytes hb _ _ lo').trans (hle lo')⟩

end VerifiedCC.Spike.Bridge
