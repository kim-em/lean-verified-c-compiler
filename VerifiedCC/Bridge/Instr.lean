/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Expr
import VerifiedCC.Bridge.AtomicMem
import VerifiedCC.IR.Cfg.Flat
import VerifiedCC.Bridge.WSel
import VerifiedCC.Bridge.BitField

/-!
# The memory bridge: instructions

`instr_sim`: whenever the source (`IR.InstrStep`, the instruction rules
`Cfg.lts` runs on) can execute an instruction other than a call or a
volatile access, the flat machine (`FAct.instr`) executes it too (a
volatile access is `vol_instr_sim`'s, by `IR.VolInstrStep` and
`FAct.vinstr`), and the source can make a
step whose temporaries and memory are related to the flat ones, with the
blocks' shapes unchanged (`Keeps`), provided no live object meets the
bytes the flat machine reserves and no writable object meets the bytes
it treats as read-only (`Avoids`).

A pointer-to-integer conversion is defined only if every address the
conversion may give is representable (`InstrStep.ptrToInt`), so the flat
placement's address is too.

`va_start` is a store of the `va_list` bytes: the source's
(`C.vaListBytes`) and the flat ones (`Cfg.fvaListBytes`) are related
(`vaListBytes_rel`) through what the activation relation gives of the
variadic frame (`VaTgts`, from `VaAt`). `va_end` leaves the flat memory
unchanged, as the source keeps the bytes, clears the mark and commits
the pointer's resolution (`Mem.commit`, which may record an ambiguous
pointer's choice), none of which the flat memory sees (`MemInv.vaEnd`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {m : Mem} {f : FMem}

/-! ### Bytes no live object meets -/

/-- No live object `sel` selects meets a byte of `R`. -/
def Avoids (ta : TA) (m : Mem) (R : Nat → Bool) (sel : Block → Bool) : Prop :=
  ∀ b blk a i, m.blocks b = some blk → blk.alive = true → blk.isObject = true → sel blk = true →
    ta b = some a → i < blk.size → R (a + i) = false

theorem Avoids.touches {R : Nat → Bool} {sel : Block → Bool} (h : Avoids ta m R sel) {b : BlockId}
    {blk : Block} {a off n : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (ho : blk.isObject = true) (hs : sel blk = true) (hta : ta b = some a) (hoff : off + n ≤ blk.size) :
    Flat.touches R (a + off) n = false := by
  simp only [Flat.touches, List.any_eq_false, List.mem_range]
  intro i hi
  rw [Nat.add_assoc, h b blk a (off + i) hb hal ho hs hta (by omega)]
  simp

/-- A store's bytes (`Block.WritableBytes`) avoid the bytes the
writable blocks avoid. -/
theorem Avoids.touchesW {R : Nat → Bool} (h : Avoids ta m R wSel) {b : BlockId}
    {blk : Block} {a off n : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (ho : blk.isObject = true) (hw : blk.WritableBytes off n) (hta : ta b = some a) (hoff : off + n ≤ blk.size) :
    Flat.touches R (a + off) n = false := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [Flat.touches]
  · exact h.touches hb hal ho (wSel_of_writableBytes hw hn hoff) hta hoff

theorem Avoids.keeps {ta' : TA} {m' : Mem} {R : Nat → Bool} {sel : Block → Bool} (h : Avoids ta m R sel)
    (hk : Keeps m m') (hta : ∀ b, (m.blocks b).isSome → ta' b = ta b)
    (hsel : SelOK sel := by first | exact selOK_wSel | exact selOK_const _) : Avoids ta' m' R sel := by
  intro b blk' a i hb' hal ho hs hta' hi
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, e4, -, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    have ho' : blk.isObject = true := by unfold Block.isObject at ho ⊢; rw [← e4]; exact ho
    rw [hta b (by simp [hb])] at hta'
    exact h b blk a i hb (e3 ▸ hal) ho' (by rw [← hsel blk blk' e4 (hk.ty b blk blk' hb hb') e1]; exact hs)
      hta' (e1 ▸ hi)

/-! ### Volatile bytes

The flat machine's ordinary accesses refuse the layout's volatile bytes
(`Cfg.ordReserved`, `FlatLayout.vols`; volatile part (c), c-1c-ii-b).
Such a byte meets no live object except as a byte of that object with
a volatile bit (`VolAt`), so an ordinary access the source makes that
hits no volatile bit of its object (`IR.NoVolHit`) touches none
(`VolAt`, `Bridge/Init.lean`). An ordinary `entry` load (`IR.LoadOk`)
may read volatile bits of its block, a slot, and so may touch the
slot's volatile bytes in `Cfg.volAllB`; it touches none of the *static*
volatile bytes for a separate reason, the slot's place in the stack
(`ActRel.slot_notVol`, `FlatLayout.WF.volB_stack`; the premise `hVs` of
`instr_sim`, for an entry read only). The flat machine checks an entry
read against `accReserved` and the static volatile bytes alone
(`Cfg.instrReserved`, `Cfg.entryReserved`). -/

/-- With no bytes, `VolAt` is trivial. -/
theorem VolAt.of_false {V : Nat → Bool} (h : ∀ x, V x = false) : VolAt ta m V :=
  fun _ _ a i _ _ _ _ _ hv => absurd hv (by rw [h (a + i)]; decide)

/-- An access of `n` bytes at offset `off` of a live object that hits
none of its volatile bits touches no byte of `V`. -/
theorem VolAt.byte {V : Nat → Bool} (h : VolAt ta m V) {b : BlockId} {blk : Block} {a off n i : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : off + n ≤ blk.size) (hnv : NoVolHit m b off n) (hi : i < n) : V (a + off + i) = false := by
  cases hv : V (a + off + i) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, k, h1, h2, hk, hj⟩ :=
      h b blk a (off + i) hb hal ho hta (by omega) (by rw [← Nat.add_assoc]; exact hv)
    exact hnv blk hb ⟨j, k, by omega, by omega, hk, hj⟩

theorem VolAt.touches {V : Nat → Bool} (h : VolAt ta m V) {b : BlockId} {blk : Block} {a off n : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : off + n ≤ blk.size) (hnv : NoVolHit m b off n) : Flat.touches V (a + off) n = false := by
  simp only [Flat.touches, List.any_eq_false, List.mem_range]
  intro i hi
  rw [h.byte hb hal ho hta hoff hnv hi]
  simp

theorem VolAt.keeps {ta' : TA} {m' : Mem} {V : Nat → Bool} (h : VolAt ta m V) (hk : Keeps m m')
    (hta : ∀ b, (m.blocks b).isSome → ta' b = ta b) : VolAt ta' m' V := by
  intro b blk' a i hb' hal ho hta' hi hv
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, e4, -, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    have ho' : blk.isObject = true := by unfold Block.isObject at ho ⊢; rw [← e4]; exact ho
    rw [hta b (by simp [hb])] at hta'
    rw [volBits_congr (hk.ty b blk blk' hb hb') e1]
    exact h b blk a i hb (e3 ▸ hal) ho' hta' (e1 ▸ hi) hv

theorem VolCover.keeps {ta' : TA} {m' : Mem} {V : Nat → Bool} (h : VolCover ta m V) (hk : Keeps m m')
    (hta : ∀ b, (m.blocks b).isSome → ta' b = ta b) : VolCover ta' m' V := by
  intro b blk' a j k hb' hal ho hta' hv
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, e4, -, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    have ho' : blk.isObject = true := by unfold Block.isObject at ho ⊢; rw [← e4]; exact ho
    rw [hta b (by simp [hb])] at hta'
    rw [volatileAt_congr (hk.ty b blk blk' hb hb') e1] at hv
    exact h b blk a j k hb (e3 ▸ hal) ho' hta' hv

theorem VolCoverStk.keeps {FL : FlatLayout} {ta' : TA} {m' : Mem} (h : VolCoverStk FL ta m) (hk : Keeps m m')
    (hta : ∀ b, (m.blocks b).isSome → ta' b = ta b) : VolCoverStk FL ta' m' := by
  intro b blk' a j k hb' hal ho hta' hv
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, e4, e5, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    have ho' : blk.isObject = true := by unfold Block.isObject at ho ⊢; rw [← e4]; exact ho
    rw [hta b (by simp [hb])] at hta'
    rw [volatileAt_congr (hk.ty b blk blk' hb hb') e1] at hv
    rw [e5]
    exact h b blk a j k hb (e3 ▸ hal) ho' hta' hv

/-- **An access that hits a volatile bit of its object touches `V`**
(`VolCover`): the converse of `VolAt.touches`, for the atomic accesses'
hit (`FAct.atomHit`, `IR.AtomVolInstrStep`). -/
theorem VolCover.touches {V : Nat → Bool} (h : VolCover ta m V) {b : BlockId} {blk : Block} {a off n : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hnv : ¬ NoVolHit m b off n) : Flat.touches V (a + off) n = true := by
  have : ∃ j k, off ≤ j ∧ j < off + n ∧ blk.VolatileAt j k := by
    refine Classical.byContradiction fun hno => hnv fun blk' hb' ⟨j, k, h1, h2, _, hv⟩ => hno ?_
    rw [hb] at hb'; cases hb'
    exact ⟨j, k, h1, h2, hv⟩
  obtain ⟨j, k, h1, h2, hv⟩ := this
  simp only [Flat.touches, List.any_eq_true, List.mem_range]
  refine ⟨j - off, by omega, ?_⟩
  have := h b blk a j k hb hal ho hta hv
  rw [show a + off + (j - off) = a + j by omega]
  exact this

theorem touches_or (R V : Nat → Bool) (a n : Nat) :
    Flat.touches (fun x => R x || V x) a n = (Flat.touches R a n || Flat.touches V a n) := by
  simp only [Flat.touches]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.any_cons, ih]; cases R (a + x) <;> cases V (a + x) <;> simp

/-! ### Widths and chunks -/

theorem chunk_size (t : Sty) : (Cfg.chunkOf t).size = t.width / 8 := by
  cases t with
  | int w s => cases w <;> rfl
  | ptr => rfl
  | flt f => cases f <;> rfl

theorem width_eq (t : Sty) : t.width = 8 * (Cfg.chunkOf t).size := by
  cases t with
  | int w s => cases w <;> rfl
  | ptr => rfl
  | flt f => cases f <;> rfl

theorem chunk_ne_bool (t : Sty) : Cfg.chunkOf t ≠ .bool := by
  cases t <;> simp [Cfg.chunkOf]

theorem intOfBytes_fits {w : Bits} (s : Bool) {ints : List (BitVec 8)} (hl : ints.length = w.bytes) :
    Sty.IntFits w s (intOfBytes s ints) := by
  have h8 : 8 * ints.length = w.n := by rw [hl]; cases w <;> rfl
  have hlt := natOfBytes_lt ints
  rw [h8] at hlt
  have := ival_fits (w := w) s (BitVec.ofNat w.n (natOfBytes ints))
  unfold ival at this
  unfold intOfBytes
  rw [h8]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at this ⊢
    rwa [Nat.mod_eq_of_lt hlt] at this
  · simpa using this

/-- An integer the source loads at an integer type is representable in it. -/
theorem load_int_fits {w : Bits} {s : Bool} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {i : Int}
    (h : Mem.Load m (Cfg.chunkOf (.int w s)) al p b off m' (.int i)) : Sty.IntFits w s i := by
  change Mem.Load m (.int w.bytes s) al p b off m' (.int i) at h
  cases h with
  | mk hR hb hD =>
    rename_i blk
    have hl : (Mem.getBytes blk off (Chunk.int w.bytes s).size).length = w.bytes := by
      simp [Mem.getBytes, Chunk.size]
    generalize Mem.getBytes blk off (Chunk.int w.bytes s).size = bs at hD hl
    generalize hv : Val.int i = v at hD
    cases hD with
    | int _ hib =>
      cases hv
      obtain ⟨hl', -⟩ := (mapM_eq_some_iff _ _ _).1 hib
      exact intOfBytes_fits s (hl'.trans hl)
    | indet _ _ _ => split at hv <;> cases hv

/-- The source never loads an integer at a pointer type. -/
theorem load_ptr_not_int {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {i : Int}
    (h : Mem.Load m (Cfg.chunkOf .ptr) al p b off m' (.int i)) : False := by
  change Mem.Load m .ptr al p b off m' (.int i) at h
  cases h with
  | mk _ _ hD =>
    generalize hv : Val.int i = v at hD
    cases hD with
    | ptrWhole => cases hv
    | ptrInts => cases hv
    | indet hc => exact hc rfl
    | ptrIndet => cases hv

/-- The source never loads a pointer at an integer type. -/
theorem load_int_not_ptr {w : Bits} {s : Bool} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {q : Ptr}
    (h : Mem.Load m (Cfg.chunkOf (.int w s)) al p b off m' (.ptr q)) : False := by
  change Mem.Load m (.int w.bytes s) al p b off m' (.ptr q) at h
  cases h with
  | mk _ _ hD =>
    generalize hv : Val.ptr q = v at hD
    cases hD with
    | int => cases hv
    | indet _ _ _ => split at hv <;> cases hv

/-- The source loads a floating value only at a floating type, of its
format. -/
theorem load_fltOk {t : Sty} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m (Cfg.chunkOf t) al p b off m' v) : FltOk t v := by
  cases h with
  | mk _ _ hD =>
    cases t with
    | flt fm =>
      simp only [Cfg.chunkOf] at hD
      cases fm <;> cases hD <;> first | rfl | trivial | (split <;> trivial)
    | _ => simp only [Cfg.chunkOf] at hD; (cases hD <;> first | trivial | (split <;> trivial))

/-- The source never loads an integer or a pointer at a floating type. -/
theorem load_flt_val {fm : FFmt} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m (Cfg.chunkOf (.flt fm)) al p b off m' v) : (∀ i, v ≠ .int i) ∧ ∀ q, v ≠ .ptr q := by
  change Mem.Load m (.flt fm) al p b off m' v at h
  cases h with
  | mk _ _ hD =>
    cases hD with
    | flt => cases fm <;> simp [fltOfBytes]
    | indet => split <;> simp

theorem valRel_cast {n n' : Nat} (h : n = n') {v : Val} {ws : List (BitVec 8)}
    (hv : ValRel ta m n v (ofBytes n ws)) : ValRel ta m n' v (ofBytes n' ws) := by subst h; exact hv

theorem ofBytes_cast {n n' : Nat} (h : n = n') {ws : List (BitVec 8)} {i : Int}
    (hv : ofBytes n ws = BitVec.ofInt n i) : ofBytes n' ws = BitVec.ofInt n' i := by subst h; exact hv

/-- The source loads only a pointer, or an indeterminate value, as a
pointer to a function. -/
theorem load_fn_val {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m .fnPtr al p b off m' v) : (∃ bs, v = .mixed bs) ∨ ∃ q, v = .ptr q := by
  cases h with
  | mk _ _ hD =>
    cases hD with
    | fnWhole => exact .inr ⟨_, rfl⟩
    | fnInts => exact .inr ⟨_, rfl⟩
    | fnIndet => exact .inl ⟨_, rfl⟩
    | indet _ hc => exact (hc rfl).elim

theorem fnChunk_ne_bool (t : Sty) : fnChunk (Cfg.chunkOf t) ≠ .bool := by
  cases t <;> simp [Cfg.chunkOf, fnChunk]

@[simp] theorem fnChunk_size (c : Chunk) : (fnChunk c).size = c.size := by
  cases c <;> rfl

/-- A loaded value and the flat word read. -/
theorem load_trel {t : Sty} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    {ws : List (BitVec 8)} (hL : Mem.Load m (Cfg.chunkOf t) al p b off m' v)
    (hv : ValRel ta m' (8 * (Cfg.chunkOf t).size) v (ofBytes (8 * (Cfg.chunkOf t).size) ws)) :
    TRel ta m' t v (ofBytes t.width ws) := by
  cases t with
  | ptr => exact ⟨hv, (fun i e => by subst e; exact (load_ptr_not_int hL).elim), fun _ _ => rfl, load_fltOk hL⟩
  | flt fm =>
    obtain ⟨hi, hq⟩ := load_flt_val hL
    exact ⟨valRel_cast (width_eq (.flt fm)).symm hv, (fun i e => (hi i e).elim), (fun q e => (hq q e).elim),
      load_fltOk hL⟩
  | int w s =>
    have hf : ∀ i, v = .int i → Sty.IntFits w s i := fun i e => by subst e; exact load_int_fits hL
    have e8 := width_eq (.int w s)
    refine ⟨valRel_cast e8.symm hv, fun i e => ?_, (fun q e => by subst e; exact (load_int_not_ptr hL).elim),
      load_fltOk hL⟩
    have hfi := hf i e; subst e
    show ival s (ofBytes (Sty.int w s).width ws) = i
    rw [ofBytes_cast e8.symm hv]; exact ival_ofInt hfi

/-! ### Locations of accesses -/

theorem MemInv.load_loc (hI : MemInv ta m f) {c : Chunk} {al : Nat} {p : Ptr} {t : Nat} {b : BlockId} {off : Nat}
    {m' : Mem} {v : Val} (hp : PtrTgt ta m p t) (hL : Mem.Load m c al p b off m' v) :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ ta b = some a ∧
      off + c.size ≤ blk.size ∧ t = a + off := by
  cases hL with
  | mk hR _ _ => exact hI.resolve hp.norm hR

theorem fillUndef_getElem {bs : List AByte} {xs : List (BitVec 8)} (hl : xs.length = bs.length) (i : Nat)
    (hi : i < bs.length) :
    (C.Mem.fillUndef bs xs)[i]'(by rw [C.Mem.fillUndef_length hl]; exact hi) =
      if bs[i] = .undef then .int (xs[i]'(hl ▸ hi)) else bs[i] := by
  induction bs generalizing xs i with
  | nil => simp at hi
  | cons a bs ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      cases i with
      | zero => cases a <;> simp [C.Mem.fillUndef]
      | succ i =>
        have := ih hl i (by simpa using hi)
        cases a <;> simpa [C.Mem.fillUndef] using this

/-- **A wide read's pick** (`Mem.LoadV.wide`), at any wide chunk `c`
(`Chunk.wide`: since #839 the pointer chunks too): a read of bytes of an
object that is not `register`-like, one of which at least is
indeterminate, picks the flat bytes for them, which keeps the memories
related, and then reads the bytes, which spell the flat word. The
proof makes the returned `Mem.Load` from the memory with the pick made
(`m₂`); the statement leaves `m₂` unrelated to the `LoadV`'s pick. -/
theorem MemInv.loadV_wide_gen (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId}
    {off : Nat} {m₁ : Mem} {v₁ : Val} {ws : List (BitVec 8)} (hp : PtrTgt ta m p tt)
    (hL₁ : Mem.Load m c al p b off m₁ v₁) (hread : readBytes f tt c.size = some ws)
    (hw : c.wide = true)
    (hpk : ∃ blk, m.blocks b = some blk ∧ blk.regLike = false ∧
      ∃ i, i < c.size ∧ blk.contents (off + i) = .undef) :
    ∃ m' v m₂, Mem.LoadV m c al p b off m' v ∧ Mem.Load m₂ c al p b off m' v ∧ MemInv ta m' f ∧
      MemExt ta ta m m' ∧ Keeps m m' ∧ ValRel ta m' (8 * c.size) v (ofBytes (8 * c.size) ws) := by
  obtain ⟨blk₀, a₀, hb₀, hal, ho, hta, hoff, rfl⟩ := hI.load_loc hp hL₁
  obtain ⟨blk, hb, hreg, i₀, hi₀, hu₀⟩ := hpk
  have e : blk = blk₀ := Option.some.inj (hb.symm.trans hb₀)
  subst e
  have hR : m.Resolve (m.norm p) c.size al b off := by cases hL₁ with | mk hR _ _ => exact hR
  obtain ⟨hwl, hws⟩ := readBytes_spec hread
  have hgl : (Mem.getBytes blk off ws.length).length = ws.length := by simp [Mem.getBytes]
  have hfl : (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws).length = ws.length :=
    by rw [C.Mem.fillUndef_length hgl.symm, hgl]
  have hIP : MemInv ta (m.update b (Mem.setBytes blk off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws))) f := by
    refine hI.setBytes hb hal ho hta (ws := ws) (by rw [hfl]) (by rw [hfl, hwl]; exact hoff) (fun i h => ?_)
      (fun j => ?_)
    · have hi : i < ws.length := by rw [hfl] at h; exact h
      have hgi : i < (Mem.getBytes blk off ws.length).length := by rw [hgl]; exact hi
      rw [fillUndef_getElem hgl.symm i hgi]
      split
      · simp [ByteRel]
      · obtain ⟨w, hfw, hrel⟩ := hI.contents b blk a₀ (off + i) hb hal ho hta (by rw [hwl] at hi; omega)
        have e : f (a₀ + off + i) = some (ws[i]'hi) := hws i (by rw [← hwl]; exact hi)
        rw [show a₀ + (off + i) = a₀ + off + i by omega, e] at hfw
        cases hfw
        simpa [Mem.getBytes] using hrel
    · split
      · rename_i hj
        obtain ⟨hj₁, hj₂⟩ := hj
        have hi : j - (a₀ + off) < c.size := by rw [← hwl]; omega
        have e := hws (j - (a₀ + off)) hi
        rw [show a₀ + off + (j - (a₀ + off)) = j by omega] at e
        rw [e, List.getElem?_eq_getElem]
      · rfl
  have hextP := memExt_update (ta := ta) hb (x := Mem.setBytes blk off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws))
    rfl id
  have hkP := Keeps.setBytes hb off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws)
  have hRP := C.Mem.resolve_update_setBytes hb off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws) hR
  rw [← C.Mem.norm_update_setBytes hb off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws) p] at hRP
  obtain ⟨ws', hread', m', v, hL', hI', hext, hk, hv⟩ :=
    hIP.load_res hcb (hextP.ptrTgt hp) hRP (blk := Mem.setBytes blk off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws)) (by simp [Mem.update])
  rw [hread] at hread'; cases hread'
  have hpick : C.Mem.PickAt m b off ws
      (m.update b (Mem.setBytes blk off (C.Mem.fillUndef (Mem.getBytes blk off ws.length) ws))) :=
    .mk hb hal hreg ⟨i₀, by rw [hwl]; exact hi₀, hu₀⟩
  exact ⟨m', v, _, Mem.LoadV.wide hw hL₁ hwl hpick hL', hL', hI', hextP.trans hext, hkP.trans hk, hv⟩

/-- **A scalar read at a chunk other than a character's**
(`Mem.LoadV` at `c`): whenever the source can make it, the flat machine
reads the bytes at the pointer's target address, and the source can make
it with a value related to the word they spell, the value being a
`Mem.Load`'s (from `m`, or, after a pick, from the memory with the
flat bytes picked, `MemInv.loadV_wide_gen`; the statement does not
relate `m₂` to the pick). -/
theorem MemInv.loadV_nonchar (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) (hc1 : ∀ s, c ≠ .int 1 s)
    {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId} {off : Nat} {m₀ : Mem} {v₀ : Val} (hp : PtrTgt ta m p tt)
    (hL : Mem.LoadV m c al p b off m₀ v₀) :
    ∃ ws, readBytes f tt c.size = some ws ∧
      ∃ m' v m₂, Mem.LoadV m c al p b off m' v ∧ Mem.Load m₂ c al p b off m' v ∧ MemInv ta m' f ∧
        MemExt ta ta m m' ∧ Keeps m m' ∧ ValRel ta m' (8 * c.size) v (ofBytes (8 * c.size) ws) := by
  obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
  obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load hcb hp hL₁
  refine ⟨ws, hread, ?_⟩
  by_cases hnp : Mem.NoPick m c b off v
  · exact ⟨m', v, m, Mem.LoadV.ofNoPick hL' hnp, hL', hI', hext, hk, hv⟩
  have hw : c.wide = true := Classical.byContradiction fun hw =>
    hnp ⟨fun s e => absurd e (hc1 s), fun e => absurd e hw⟩
  obtain ⟨blk, hb⟩ : ∃ blk, m.blocks b = some blk := by cases hL' with | mk _ hb _ => exact ⟨_, hb⟩
  have hpk : ∃ blk, m.blocks b = some blk ∧ blk.regLike = false ∧
      ∃ i, i < c.size ∧ blk.contents (off + i) = .undef := by
    refine ⟨blk, hb, ?_, ?_⟩
    · cases hr : blk.regLike
      · rfl
      · exact (hnp ⟨fun s e => absurd e (hc1 s), fun _ _ => ⟨blk, hb, .inl hr⟩⟩).elim
    · exact Classical.byContradiction fun hne => hnp ⟨fun s e => absurd e (hc1 s), fun _ _ =>
        ⟨blk, hb, .inr fun i hi hu => hne ⟨i, hi, hu⟩⟩⟩
  exact hI.loadV_wide_gen hcb hp hL' hread hw hpk

/-- **A wide read's pick** at the chunk of an IR type (`MemInv.loadV_wide_gen`). -/
theorem MemInv.loadAt_wide (hI : MemInv ta m f) {t : Sty} {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId}
    {off : Nat} {m₁ : Mem} {v₁ : Val} {ws : List (BitVec 8)} (hp : PtrTgt ta m p tt)
    (hL₁ : Mem.Load m (Cfg.chunkOf t) al p b off m₁ v₁) (hread : readBytes f tt (Cfg.chunkOf t).size = some ws)
    (hw : (Cfg.chunkOf t).wide = true)
    (hpk : ∃ blk, m.blocks b = some blk ∧ blk.regLike = false ∧
      ∃ i, i < (Cfg.chunkOf t).size ∧ blk.contents (off + i) = .undef) :
    ∃ m' v, LoadAt .char m (Cfg.chunkOf t) al p b off m' v ∧ MemInv ta m' f ∧ MemExt ta ta m m' ∧
      Keeps m m' ∧ TRel ta m' t v (ofBytes t.width ws) := by
  obtain ⟨m', v, m₂, hLV, hL', hI', hext, hk, hv⟩ := hI.loadV_wide_gen (chunk_ne_bool t) hp hL₁ hread hw hpk
  exact ⟨m', v, hLV, hI', hext, hk, load_trel hL' hv⟩

/-- **A flagged load** (`LoadAt`): whenever the source can make it, the
flat machine reads the bytes at the pointer's target address, and the
source can make it with a value related to the word they spell. A
character read's pick (`Mem.LoadChar.pick`) picks the byte the flat
memory holds, which keeps the memories related. -/
theorem MemInv.loadAt₀ (hI : MemInv ta m f) {t : Sty} {ch : LoadKind} {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId}
    {off : Nat} {m₀ : Mem} {v₀ : Val} (hp : PtrTgt ta m p tt) (hL : LoadAt ch m (Cfg.chunkOf t) al p b off m₀ v₀)
    (hc : ch ≠ .entry) :
    ∃ ws, readBytes f tt (Cfg.chunkOf t).size = some ws ∧
      ∃ m' v, LoadAt ch m (Cfg.chunkOf t) al p b off m' v ∧ MemInv ta m' f ∧ MemExt ta ta m m' ∧ Keeps m m' ∧
        TRel ta m' t v (ofBytes t.width ws) := by
  cases ch
  case entry => exact absurd rfl hc
  case fnPtr =>
    cases t with
    | ptr =>
      have hL : Mem.LoadV m .fnPtr al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, m₂, hLV, hL', hI', hext, hk, hv⟩ :=
        hI.loadV_nonchar (c := .fnPtr) (by decide) (by intro s h; cases h) hp hL
      refine ⟨ws, hread, m', v, hLV, hI', hext, hk, ⟨hv, fun i e => ?_, fun _ _ => rfl, ?_⟩⟩
      · subst e; rcases load_fn_val hL' with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rcases load_fn_val hL' with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> trivial
    | int w s' =>
      have hL : Mem.Load m (Cfg.chunkOf (.int w s')) al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool _) hp hL
      exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel (t := .int w s') hL' hv⟩
    | flt fm =>
      have hL : Mem.Load m (Cfg.chunkOf (.flt fm)) al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool _) hp hL
      exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel hL' hv⟩
  case plain =>
    obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool t) hp hL
    exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel hL' hv⟩
  obtain ⟨m₁, v₁, hL₁⟩ : ∃ m₁ v₁, Mem.Load m (Cfg.chunkOf t) al p b off m₁ v₁ := Mem.LoadV.toLoad hL
  obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool t) hp hL₁
  by_cases hnp : Mem.NoPick m (Cfg.chunkOf t) b off v
  · exact ⟨ws, hread, m', v, Mem.LoadV.ofNoPick hL' hnp, hI', hext, hk, load_trel hL' hv⟩
  by_cases hch : ∃ s, Cfg.chunkOf t = .int 1 s
  case neg =>
    have hw : (Cfg.chunkOf t).wide = true := Classical.byContradiction fun hw =>
      hnp ⟨fun s e => absurd ⟨s, e⟩ hch, fun e => absurd e hw⟩
    have hvi : v.Indet := Classical.byContradiction fun h =>
      hnp ⟨fun s e => absurd ⟨s, e⟩ hch, fun _ hi => absurd hi h⟩
    obtain ⟨bs, rfl⟩ : ∃ bs, v = .mixed bs := by
      cases v with
      | mixed bs => exact ⟨bs, rfl⟩
      | undef => exact absurd rfl (Mem.load_wide_ne_undef hL' hw)
      | _ => simp [Val.Indet] at hvi
    obtain ⟨blk, hb⟩ : ∃ blk, m.blocks b = some blk := by cases hL' with | mk _ hb _ => exact ⟨_, hb⟩
    have hpk : ∃ blk, m.blocks b = some blk ∧ blk.regLike = false ∧
        ∃ i, i < (Cfg.chunkOf t).size ∧ blk.contents (off + i) = .undef := by
      refine ⟨blk, hb, ?_, ?_⟩
      · cases hr : blk.regLike
        · rfl
        · exact (hnp ⟨fun s e => absurd ⟨s, e⟩ hch, fun _ _ => ⟨blk, hb, .inl hr⟩⟩).elim
      · exact Classical.byContradiction fun hne => hnp ⟨fun s e => absurd ⟨s, e⟩ hch, fun _ _ =>
          ⟨blk, hb, .inr fun i hi hu => hne ⟨i, hi, hu⟩⟩⟩
    exact ⟨ws, hread, hI.loadAt_wide hp hL' hread hw hpk⟩
  obtain ⟨s, hc, hvu, hall⟩ : ∃ s, Cfg.chunkOf t = .int 1 s ∧ v = .undef ∧
      ∀ blk, m.blocks b = some blk → blk.regLike = false ∧ blk.contents off = .undef := by
    obtain ⟨s₀, hc₀⟩ := hch
    refine Classical.byContradiction fun hne => hnp ⟨fun s hc hvu => ?_, fun hw => by rw [hc₀] at hw; cases hw⟩
    obtain ⟨blk, hb⟩ : ∃ blk, m.blocks b = some blk := by cases hL' with | mk _ hb _ => exact ⟨_, hb⟩
    refine ⟨blk, hb, ?_⟩
    cases hr : blk.regLike
    · by_cases hu : blk.contents off = .undef
      · exact (hne ⟨s, hc, hvu, fun blk' hb' => by rw [hb] at hb'; cases hb'; exact ⟨hr, hu⟩⟩).elim
      · exact .inr hu
    · exact .inl rfl
  subst hvu
  obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.load_loc hp hL'
  obtain ⟨hr, hu⟩ := hall blk hb
  obtain ⟨rfl, hb'⟩ := Mem.pick_mem (hc ▸ hL') hb hu
  -- The type is a byte's.
  obtain ⟨rfl⟩ : t = .int .b8 s := by
    cases t with
    | int w s' =>
      simp only [Cfg.chunkOf, Chunk.int.injEq] at hc
      obtain ⟨hw, rfl⟩ := hc
      cases w <;> simp [Bits.bytes, Bits.n] at hw ⊢
    | ptr => simp [Cfg.chunkOf] at hc
    | flt fm => cases fm <;> simp [Cfg.chunkOf] at hc
  -- The flat byte.
  obtain ⟨w, rfl, hfw⟩ : ∃ w, ws = [w] ∧ f (a₀ + off) = some w := by
    simp only [readBytes, show (Cfg.chunkOf (.int .b8 s)).size = 1 from rfl, List.range_one, List.mapM_cons,
      List.mapM_nil, Nat.add_zero] at hread
    cases h : f (a₀ + off) with
    | none => simp [h] at hread
    | some w => simp [h] at hread; exact ⟨w, hread.symm, rfl⟩
  have hsize : off + [(.int w : AByte)].length ≤ blk.size := by
    have : (Cfg.chunkOf (.int .b8 s)).size = 1 := rfl
    simpa [this] using hoff
  have hpick : Mem.LoadV m (.int 1 s) al p b off ((m.commit p true).update b (Mem.setBytes blk off [.int w]))
      (.int (C.intOfBytes s [w])) := Mem.LoadV.char (Mem.LoadChar.pick (x := w) hL' hb hr hu)
  refine ⟨[w], hread, _, _, hpick, ?_, ?_, ?_, ?_⟩
  · refine hI'.setBytes hb' hal ho hta (ws := [w]) rfl hsize (fun i h => ?_) (fun j => ?_)
    · simp at h; subst h; simp [ByteRel]
    · split
      · rename_i hj
        have : j = a₀ + off := by simp at hj; omega
        subst this; simp [hfw]
      · rfl
  · exact hext.trans (memExt_update hb' rfl id)
  · exact hk.trans (Keeps.setBytes hb' off _)
  · have hfit : Sty.IntFits .b8 s (C.intOfBytes s [w]) := intOfBytes_fits s rfl
    have hw8 : BitVec.ofInt 8 (C.intOfBytes s [w]) = ofBytes 8 [w] := ofInt_intOfBytes s [w]
    refine ⟨?_, fun i e => ?_, fun q e => (by cases e), trivial⟩
    · show ofBytes 8 [w] = BitVec.ofInt 8 (C.intOfBytes s [w])
      exact hw8.symm
    · cases e
      show ival s (ofBytes 8 [w]) = _
      rw [← hw8]; exact ival_ofInt hfit

/-! ### Atomic accesses (docs/design/ATOMICS.md, PR A2) -/

theorem aChunk_size_chunk (fn : Bool) (t : Sty) : (aChunk fn t).size = (Cfg.chunkOf t).size := by
  unfold aChunk; split <;> simp

/-- **An atomic load** (`IR.InstrStep.aload`, and the read of
`IR.InstrStep.armw`): a `Mem.Load` at `aChunk`, as a plain load, and
for `fn` at the IR type `ptr` at `Chunk.fnPtr`, which does not pick. -/
theorem MemInv.aload (hI : MemInv ta m f) {t : Sty} {fn : Bool} {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId}
    {off : Nat} {m₀ : Mem} {v₀ : Val} (hp : PtrTgt ta m p tt) (hL : Mem.Load m (aChunk fn t) al p b off m₀ v₀) :
    ∃ ws, readBytes f tt (Cfg.chunkOf t).size = some ws ∧
      ∃ m' v, Mem.Load m (aChunk fn t) al p b off m' v ∧ MemInv ta m' f ∧ MemExt ta ta m m' ∧ Keeps m m' ∧
        TRel ta m' t v (ofBytes t.width ws) := by
  cases fn
  case false =>
    have hL : Mem.Load m (Cfg.chunkOf t) al p b off m₀ v₀ := hL
    obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool t) hp hL
    exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel hL' hv⟩
  case true =>
    cases t with
    | ptr =>
      have hL : Mem.Load m .fnPtr al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (c := .fnPtr) (by decide) hp hL
      refine ⟨ws, hread, m', v, hL', hI', hext, hk, ⟨hv, fun i e => ?_, fun _ _ => rfl, ?_⟩⟩
      · subst e; rcases load_fn_val hL' with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rcases load_fn_val hL' with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> trivial
    | int w s =>
      have hL : Mem.Load m (Cfg.chunkOf (.int w s)) al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool _) hp hL
      exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel (t := .int w s) hL' hv⟩
    | flt fm =>
      have hL : Mem.Load m (Cfg.chunkOf (.flt fm)) al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool _) hp hL
      exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel hL' hv⟩

theorem chunk_size_pos (t : Sty) : 0 < (Cfg.chunkOf t).size := by
  rw [chunk_size]
  cases t with
  | int w s => cases w <;> simp [Sty.width, Bits.n]
  | ptr => decide
  | flt fm => cases fm <;> decide

theorem ofInt_toNat_self {n : Nat} (x : BitVec n) : BitVec.ofInt n (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofInt_convTo (w : Bits) (s : Bool) (k : Int) : BitVec.ofInt w.n (convTo w s k) = BitVec.ofInt w.n k := by
  rw [← ival_ofInt_conv, ofInt_ival]

/-- **A read-modify-write's new value** (`ARmwOp.apply`) and the flat
word (`ARmwOp.bits`), from related old values and operands: for
`xchg` the operand, for an integer operation, whose old value is an
integer wherever the source's is (`hint`), the integer the words'
operation spells, at the object's width. -/
theorem armw_value {op : ARmwOp} {t : Sty} {v y z v' : Val} {old yb : BitVec t.width} {m' : Mem}
    (hA : op.apply t v y = some z) (hint : ∀ a, v = .int a → ∃ a', v' = .int a')
    (hv' : TRel ta m' t v' old) (hy : TRel ta m' t y yb) :
    ∃ z', op.apply t v' y = some z' ∧ ValRel ta m' t.width z' (op.bits old yb) := by
  cases op
  case xchg => exact ⟨y, rfl, hy.1⟩
  all_goals
    cases t with
    | ptr => simp [ARmwOp.apply] at hA
    | flt _ => simp [ARmwOp.apply] at hA
    | int w s =>
      cases v with
      | int a =>
        cases y with
        | int c =>
          obtain ⟨a', rfl⟩ := hint a rfl
          refine ⟨_, rfl, ?_⟩
          have h1 : old = BitVec.ofInt w.n a' := hv'.1
          have h2 : yb = BitVec.ofInt w.n c := hy.1
          show _ = BitVec.ofInt w.n _
          rw [ofInt_convTo, h1, h2]
          first
            | simp only [ARmwOp.bits, BitVec.ofInt_add]; done
            | (simp only [ARmwOp.bits]
               rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]; done)
            | (simp only [ARmwOp.bits]; exact (ofInt_toNat_self _).symm)
        | _ => simp [ARmwOp.apply] at hA
      | _ => simp [ARmwOp.apply] at hA

/-- **A flagged load** (`LoadAt`), of any kind: `MemInv.loadAt₀`, an
`entry` read using the same `Mem.LoadV` rule as a `char` read, at the
load's own chunk (four bytes for an `int`). -/
theorem MemInv.loadAt (hI : MemInv ta m f) {t : Sty} {ch : LoadKind} {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId}
    {off : Nat} {m₀ : Mem} {v₀ : Val} (hp : PtrTgt ta m p tt) (hL : LoadAt ch m (Cfg.chunkOf t) al p b off m₀ v₀) :
    ∃ ws, readBytes f tt (Cfg.chunkOf t).size = some ws ∧
      ∃ m' v, LoadAt ch m (Cfg.chunkOf t) al p b off m' v ∧ MemInv ta m' f ∧ MemExt ta ta m m' ∧ Keeps m m' ∧
        TRel ta m' t v (ofBytes t.width ws) := by
  by_cases hc : ch = .entry
  · subst hc; exact hI.loadAt₀ (ch := .char) hp hL (by nofun)
  · exact hI.loadAt₀ hp hL hc

theorem MemInv.store_loc (hI : MemInv ta m f) {c : Chunk} {al : Nat} {p : Ptr} {t : Nat} {v : Val} {b : BlockId}
    {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t) (hS : Mem.Store m c al p v b off m') :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.WritableBytes off c.size ∧
      ta b = some a ∧ off + c.size ≤ blk.size ∧ t = a + off ∧ Keeps m m' := by
  cases hS with
  | mk hR hb hwr henc =>
    rename_i blk bs
    obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    exact ⟨blk, a, hb, hal, ho, hwr, hta, hoff, rfl,
      (Keeps.ofBlocks (by simp)).trans (Keeps.setBytes (m := m.commit p true) (by simpa using hb) off bs)⟩

/-- Stores at a width equal to the chunk's. -/
theorem MemInv.store_n (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {n : Nat} (hn : n = 8 * c.size)
    {al : Nat} {p : Ptr} {t : Nat} {v : Val} {w : BitVec n} {b : BlockId} {off : Nat} {m' : Mem}
    (hp : PtrTgt ta m p t) (hv : ValRel ta m n v w) (hS : Mem.Store m c al p v b off m') :
    ∃ f', writeBytes f t (bytesOf w c.size) = some f' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' := by
  subst hn
  obtain ⟨f', h⟩ := hI.store_write hcb hp hv hS
  exact ⟨f', h, hI.store hcb hp hv hS h⟩

theorem MemInv.init_loc (hI : MemInv ta m f) {c : Chunk} {al : Nat} {p : Ptr} {t : Nat} {v : Val} {b : BlockId}
    {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t) (hS : Mem.Initialise m c al p v b off m') :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
      ta b = some a ∧ off + c.size ≤ blk.size ∧ t = a + off ∧ Keeps m m' := by
  cases hS with
  | mk hR hb henc =>
    rename_i blk bs
    obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hR
    rw [hb] at hb'; cases hb'
    exact ⟨blk, a, hb, hal, ho, hta, hoff, rfl,
      (Keeps.ofBlocks (by simp)).trans (Keeps.setBytes (m := m.commit p true) (by simpa using hb) off bs)⟩

/-- Initialisations at a width equal to the chunk's. -/
theorem MemInv.init_n (hI : MemInv ta m f) {c : Chunk} (hcb : c ≠ .bool) {n : Nat} (hn : n = 8 * c.size)
    {al : Nat} {p : Ptr} {t : Nat} {v : Val} {w : BitVec n} {b : BlockId} {off : Nat} {m' : Mem}
    (hp : PtrTgt ta m p t) (hv : ValRel ta m n v w) (hS : Mem.Initialise m c al p v b off m') :
    ∃ f', writeBytes f t (bytesOf w c.size) = some f' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' := by
  subst hn
  obtain ⟨f', h⟩ := hI.initialise_write hcb hp hv hS
  exact ⟨f', h, hI.initialise hcb hp hv hS h⟩

/-- Recording an outcome of pointer equality that the target addresses
give. -/
theorem MemInv.observe (hI : MemInv ta m f) {p q : Ptr} {t₁ t₂ : Nat} (hp : PtrTgt ta m p t₁)
    (hq : PtrTgt ta m q t₂) : MemInv ta (m.observe p q (decide (t₁ = t₂))) f :=
  ⟨hI.alloc, hI.placed, hI.pos, hI.revealed, hI.exposed, hI.disjoint, hI.contents, hI.born, hI.died,
    hI.aliveIff, fun c hc => by
      simp only [Mem.observe, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨t₁, t₂, (ptrTgt_loc_toPtr ta m).2 hp, (ptrTgt_loc_toPtr ta m).2 hq, rfl⟩
      · exact hI.cons c hc⟩

/-! ### Pointer values -/

theorem ptr_of_trel {ta : TA} {m : Mem} {q : Ptr} {x : BitVec 64} (h : TRel ta m .ptr (.ptr q) x) :
    ∃ t, PtrTgt ta m q t ∧ x = BitVec.ofNat 64 t := h.1

theorem trel_ptr {ta : TA} {m : Mem} {q : Ptr} {t : Nat} (h : PtrTgt ta m q t) :
    TRel ta m .ptr (.ptr q) (BitVec.ofNat 64 t) := ⟨⟨t, h, rfl⟩, (fun _ e => by cases e), (fun _ _ => rfl), trivial⟩

theorem trel_bool {ta : TA} {m : Mem} (b : Bool) :
    TRel ta m .cint (.int (if b then 1 else 0)) (boolBits b) := by
  rw [boolBits_eq]; exact trel_int (fits_bool b)

theorem Cfg.ptrCmpB_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {op : Cmp} (hop : op = .eq ∨ op = .ne) :
    Cfg.ptrCmpB op (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = (decide (a = b) == (op == .eq)) := by
  have e : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false]
      exact beq_false_of_ne fun h' => h (ofNat_inj ha hb h')
  rcases hop with rfl | rfl
  · simp [Cfg.ptrCmpB, e]
  · simp only [Cfg.ptrCmpB, bne, e]; cases decide (a = b) <;> rfl

theorem Cfg.ptrCmpB_rel {a o₁ o₂ : Nat} (h₁ : a + o₁ < 2 ^ 64) (h₂ : a + o₂ < 2 ^ 64) {op : Cmp}
    (hop : op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge) :
    Cfg.ptrCmpB op (BitVec.ofNat 64 (a + o₁)) (BitVec.ofNat 64 (a + o₂)) = cmpNum op.op (o₁ : Int) (o₂ : Int) := by
  have l : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → ((BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y)) = decide (x < y) := by
    intro x y hx hy; simp [BitVec.ult, ofNat_toNat hx, ofNat_toNat hy]
  have le : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → ((BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y)) = decide (x ≤ y) := by
    intro x y hx hy; simp [BitVec.ule, ofNat_toNat hx, ofNat_toNat hy]
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [Cfg.ptrCmpB, Cmp.op, cmpNum, l _ _ h₁ h₂, l _ _ h₂ h₁, le _ _ h₁ h₂, le _ _ h₂ h₁] <;>
    simp only [decide_eq_decide] <;> omega

/-! ### Copies

The flat copy (`Cfg.copyPieces`) runs piece by piece; no source byte is
written before it is read (`copyPieces_spec`'s condition, which disjoint
ranges and identical ones, `s = s`, both satisfy), so each piece reads
the original bytes, and the result is the original bytes of the source
at the destination. -/

theorem add_ofNat_toNat {x o : Nat} (h : x + o < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 o).toNat = x + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : o < 2 ^ 64), Nat.mod_eq_of_lt h]

/-- One piece of `k` bytes of a copy from `s + o` to `d + o`. -/
theorem copyPiece_spec {R W : Nat → Bool} {d s o k : Nat} {f f₀ : FMem} (hd : d + o + k < 2 ^ 64)
    (hs : s + o + k < 2 ^ 64)
    (hok : ∀ i < k, R (s + o + i) = false ∧ R (d + o + i) = false ∧ W (d + o + i) = false ∧
      (f (d + o + i)).isSome)
    (hsrc : ∀ i < k, ∃ w, f (s + o + i) = some w ∧ f₀ (s + o + i) = some w) :
    ∃ bs f₁, Cfg.loadBytes R f (BitVec.ofNat 64 s + BitVec.ofNat 64 o).toNat k = some bs ∧
      Cfg.storeBytes R W f (BitVec.ofNat 64 d + BitVec.ofNat 64 o).toNat bs = some f₁ ∧
      ∀ x, f₁ x = if d + o ≤ x ∧ x < d + o + k then f₀ (s + (x - d)) else f x := by
  rw [add_ofNat_toNat (by omega), add_ofNat_toNat (by omega)]
  obtain ⟨bs, hb⟩ := readBytes_some (f := f) (a := s + o) (n := k) fun i hi => by
    obtain ⟨w, hw, -⟩ := hsrc i hi; rw [hw]; rfl
  obtain ⟨hl, hall⟩ := readBytes_spec hb
  have tR : Flat.touches R (s + o) k = false := by
    simp only [Flat.touches, List.any_eq_false, List.mem_range]
    intro i hi; rw [(hok i hi).1]; simp
  have tR' : Flat.touches R (d + o) bs.length = false := by
    simp only [Flat.touches, List.any_eq_false, List.mem_range, hl]
    intro i hi; rw [(hok i hi).2.1]; simp
  have tW' : Flat.touches W (d + o) bs.length = false := by
    simp only [Flat.touches, List.any_eq_false, List.mem_range, hl]
    intro i hi; rw [(hok i hi).2.2.1]; simp
  obtain ⟨f₁, hw⟩ := writeBytes_some (f := f) (a := d + o) (ws := bs) fun i hi => (hok i (hl ▸ hi)).2.2.2
  refine ⟨bs, f₁, by simp [Cfg.loadBytes, tR, hb], by simp [Cfg.storeBytes, tR', tW', hw], fun x => ?_⟩
  rw [writeBytes_eq hw x, hl]
  by_cases hx : d + o ≤ x ∧ x < d + o + k
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hi : x - (d + o) < k := by omega
    obtain ⟨w, h1, h2⟩ := hsrc _ hi
    have e := hall _ hi
    rw [h1] at e
    rw [show s + (x - d) = s + o + (x - (d + o)) by omega, h2, List.getElem?_eq_getElem (by omega)]
    exact e.symm
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- `q` pieces of `k` bytes of a copy from `s + o` to `d + o` and up, no
source byte written before it is read, by the sufficient condition that
the source's `i`-th byte is none of the destination's bytes before the
`i`-th (stated byte by byte, though a piece reads all its bytes before
writing any), which disjoint ranges and identical ones satisfy. -/
theorem copyPieces_spec {R W : Nat → Bool} {d s k : Nat} {f₀ : FMem} : ∀ (q o : Nat) (f : FMem),
    d + o + k * q < 2 ^ 64 → s + o + k * q < 2 ^ 64 →
    (∀ i < k * q, R (s + o + i) = false ∧ R (d + o + i) = false ∧ W (d + o + i) = false ∧
      (f (d + o + i)).isSome) →
    (∀ i < k * q, ∃ w, f (s + o + i) = some w ∧ f₀ (s + o + i) = some w) →
    (∀ i < k * q, ∀ j < i, s + o + i ≠ d + o + j) →
    ∃ f', Cfg.copyPieces R W (BitVec.ofNat 64 d) (BitVec.ofNat 64 s) k o q f = some f' ∧
      ∀ x, f' x = if d + o ≤ x ∧ x < d + o + k * q then f₀ (s + (x - d)) else f x
  | 0, o, f, _, _, _, _, _ => ⟨f, rfl, fun x => by rw [ite_eq_right (by omega)]⟩
  | q + 1, o, f, hd, hs, hok, hsrc, hdisj => by
    have hkq : k * (q + 1) = k + k * q := by rw [Nat.mul_succ]; omega
    obtain ⟨bs, f₁, hb, hm, hf₁⟩ := copyPiece_spec (R := R) (W := W) (f := f) (f₀ := f₀) (o := o) (k := k)
      (by omega) (by omega) (fun i hi => hok i (by omega)) (fun i hi => hsrc i (by omega))
    have hf₁o : ∀ x, ¬ (d + o ≤ x ∧ x < d + o + k) → f₁ x = f x := fun x hx => by rw [hf₁ x, ite_eq_right hx]
    obtain ⟨f', hc, hf'⟩ := copyPieces_spec (R := R) (W := W) (d := d) (s := s) (k := k) (f₀ := f₀) q (o + k) f₁
      (by omega) (by omega)
      (fun i hi => by
        have := hok (k + i) (by omega)
        rw [show s + (o + k) + i = s + o + (k + i) by omega, show d + (o + k) + i = d + o + (k + i) by omega,
          hf₁o _ (by omega)]
        exact this)
      (fun i hi => by
        rw [show s + (o + k) + i = s + o + (k + i) by omega, hf₁o _ ?_]
        · exact hsrc (k + i) (by omega)
        · rintro ⟨h1, h2⟩
          exact hdisj (k + i) (by omega) (s + o + (k + i) - (d + o)) (by omega) (by omega))
      (fun i hi j hj => by
        have := hdisj (k + i) (by omega) (k + j) (by omega); omega)
    refine ⟨f', ?_, fun x => ?_⟩
    · simp only [Cfg.copyPieces, hb, hm, Option.bind_eq_bind, Option.bind_some]; exact hc
    · rw [hf' x, hf₁ x]
      by_cases h1 : d + (o + k) ≤ x ∧ x < d + (o + k) + k * q
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : d + o ≤ x ∧ x < d + o + k
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- **The flat zeroing** of a copy's padding offsets (`Cfg.zeroBytes`):
each byte `d + o`, none reserved or unwritable, all mapped, becomes 0. -/
theorem zeroBytes_spec {R W : Nat → Bool} {d : Nat} : ∀ (pad : List Nat) (f : FMem),
    (∀ o ∈ pad, d + o < 2 ^ 64 ∧ R (d + o) = false ∧ W (d + o) = false ∧ (f (d + o)).isSome) →
    ∃ f', Cfg.zeroBytes R W (BitVec.ofNat 64 d) pad f = some f' ∧
      ∀ x, f' x = if (∃ o ∈ pad, x = d + o) then some 0 else f x
  | [], f, _ => ⟨f, rfl, fun x => by simp⟩
  | o :: os, f, h => by
    obtain ⟨hlt, hR, hW, hs⟩ := h o List.mem_cons_self
    have tR : Flat.touches R (d + o) [(0 : BitVec 8)].length = false := by simp [Flat.touches, hR]
    have tW : Flat.touches W (d + o) [(0 : BitVec 8)].length = false := by simp [Flat.touches, hW]
    obtain ⟨f₁, hw⟩ := writeBytes_some (f := f) (a := d + o) (ws := [(0 : BitVec 8)]) fun i hi => by
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
      subst hi; simpa using hs
    have hf₁ : ∀ x, f₁ x = if x = d + o then some 0 else f x := fun x => by
      rw [writeBytes_eq hw x]
      by_cases hx : x = d + o
      · subst hx; simp
      · rw [if_neg (by simp only [List.length_cons, List.length_nil]; omega), if_neg hx]
    obtain ⟨f', hz, hf'⟩ := zeroBytes_spec os f₁ fun o' ho' => by
      obtain ⟨a1, a2, a3, a4⟩ := h o' (List.mem_cons_of_mem _ ho')
      refine ⟨a1, a2, a3, ?_⟩
      rw [hf₁]; split
      · rfl
      · exact a4
    refine ⟨f', ?_, fun x => ?_⟩
    · have hst : Cfg.storeBytes R W f (BitVec.ofNat 64 d + BitVec.ofNat 64 o).toNat [0] = some f₁ := by
        rw [add_ofNat_toNat hlt]; simp only [Cfg.storeBytes, tR, tW, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte]; exact hw
      simp only [Cfg.zeroBytes, hst, Option.bind_eq_bind, Option.bind_some]; exact hz
    · rw [hf' x, hf₁ x]
      by_cases h1 : ∃ o' ∈ os, x = d + o'
      · rw [if_pos h1, if_pos (by obtain ⟨o', ho', rfl⟩ := h1; exact ⟨o', List.mem_cons_of_mem _ ho', rfl⟩)]
      · rw [if_neg h1]
        by_cases h2 : x = d + o
        · rw [if_pos h2, if_pos ⟨o, List.mem_cons_self, h2⟩]
        · rw [if_neg h2, if_neg]
          rintro ⟨o', ho', rfl⟩
          rcases List.mem_cons.1 ho' with rfl | ho'
          · exact h2 rfl
          · exact h1 ⟨o', ho', rfl⟩

/-- **The flat copy**: `n` bytes from `s` to `d`, no source byte written
before it is read (by the sufficient condition that the source's `i`-th
byte is none of the destination's before the `i`-th, byte by byte:
disjoint ranges or the same satisfy it), none reserved, the destination's writable and mapped, the source's
mapped: the result holds the source's bytes at the destination. -/
theorem copyBytes_spec {R W : Nat → Bool} {d s n : Nat} {f : FMem} (hd : d + n < 2 ^ 64) (hs : s + n < 2 ^ 64)
    (hok : ∀ i < n, R (s + i) = false ∧ R (d + i) = false ∧ W (d + i) = false ∧ (f (d + i)).isSome ∧
      (f (s + i)).isSome)
    (hdisj : ∀ i < n, ∀ j < i, s + i ≠ d + j) :
    ∃ f', Cfg.copyBytes R W (BitVec.ofNat 64 d) (BitVec.ofNat 64 s) n f = some f' ∧
      ∀ x, f' x = if d ≤ x ∧ x < d + n then f (s + (x - d)) else f x := by
  have hn := Nat.div_add_mod n 8
  obtain ⟨f₁, h₁, hf₁⟩ := copyPieces_spec (R := R) (W := W) (d := d) (s := s) (k := 8) (f₀ := f) (n / 8) 0 f
    (by omega) (by omega) (fun i hi => by
      obtain ⟨a1, a2, a3, a4, -⟩ := hok i (by omega); exact ⟨by simpa using a1, by simpa using a2, by simpa using a3,
        by simpa using a4⟩)
    (fun i hi => by
      obtain ⟨-, -, -, -, a5⟩ := hok i (by omega)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 a5
      exact ⟨w, by simpa using hw, by simpa using hw⟩)
    (fun i hi j hj => by simpa using hdisj i (by omega) j (by omega))
  have hf₁o : ∀ x, ¬ (d ≤ x ∧ x < d + 8 * (n / 8)) → f₁ x = f x := fun x hx => by
    rw [hf₁ x, ite_eq_right (by simpa using hx)]
  obtain ⟨f', h₂, hf'⟩ := copyPieces_spec (R := R) (W := W) (d := d) (s := s) (k := 1) (f₀ := f) (n % 8)
    (8 * (n / 8)) f₁ (by omega) (by omega)
    (fun i hi => by
      obtain ⟨a1, a2, a3, a4, -⟩ := hok (8 * (n / 8) + i) (by omega)
      rw [Nat.add_assoc, Nat.add_assoc, hf₁o _ (by omega)]
      exact ⟨a1, a2, a3, a4⟩)
    (fun i hi => by
      obtain ⟨-, -, -, -, a5⟩ := hok (8 * (n / 8) + i) (by omega)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 a5
      rw [Nat.add_assoc, hf₁o _ ?_]
      · exact ⟨w, hw, hw⟩
      · rintro ⟨h1, h2⟩
        exact hdisj (8 * (n / 8) + i) (by omega) (s + (8 * (n / 8) + i) - d) (by omega) (by omega))
    (fun i hi j hj => by
      have := hdisj (8 * (n / 8) + i) (by omega) (8 * (n / 8) + j) (by omega); omega)
  refine ⟨f', ?_, fun x => ?_⟩
  · simp only [Cfg.copyBytes, h₁, Option.bind_eq_bind, Option.bind_some]; exact h₂
  · rw [hf' x]
    by_cases h1 : d + 8 * (n / 8) ≤ x ∧ x < d + 8 * (n / 8) + 1 * (n % 8)
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, hf₁ x]
      by_cases h2 : d + 0 ≤ x ∧ x < d + 0 + 8 * (n / 8)
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-! ### `va_list` structures (varargs-defs 1b-ii) -/

/-- Marking a `va_list` structure started or ended (`Mem.setLive`) keeps
`MemInv`: the mark is source bookkeeping the flat memory does not hold. -/
theorem MemInv.setLive (hI : MemInv ta m f) (b : BlockId) (off : Nat) (x : Bool) :
    MemInv ta (m.setLive b off x) f := by
  cases hI; constructor <;> assumption

/-- Related bytes, appended. -/
theorem byteRel_append {xs ys : List AByte} {ws vs : List (BitVec 8)} (h₁ : ws.length = xs.length)
    (h₂ : vs.length = ys.length) (r₁ : ∀ i (h : i < xs.length), ByteRel ta m xs[i] (ws[i]'(h₁ ▸ h)))
    (r₂ : ∀ i (h : i < ys.length), ByteRel ta m ys[i] (vs[i]'(h₂ ▸ h))) :
    ∃ hl : (ws ++ vs).length = (xs ++ ys).length,
      ∀ i (h : i < (xs ++ ys).length), ByteRel ta m (xs ++ ys)[i] ((ws ++ vs)[i]'(hl ▸ h)) := by
  refine ⟨by simp [h₁, h₂], fun i h => ?_⟩
  by_cases hi : i < xs.length
  · rw [List.getElem_append_left hi, List.getElem_append_left (h₁ ▸ hi)]; exact r₁ i hi
  · have hi' : ws.length ≤ i := by omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right hi']
    have := r₂ (i - xs.length) (by simp at h; omega)
    simp only [h₁]; exact this

/-- The four bytes of a 32-bit offset, as `C.vaListBytes` and
`Cfg.fvaListBytes` spell them. -/
theorem byteRel_int4 (n : Nat) :
    ∀ i (h : i < ((C.bytesOfInt 4 n).map AByte.int).length),
      ByteRel ta m ((C.bytesOfInt 4 n).map AByte.int)[i]
        ((bytesOf (BitVec.ofNat 32 n) 4)[i]'(by simp [C.bytesOfInt, length_bytesOf] at h ⊢; omega)) := by
  intro i h
  have e : C.bytesOfInt 4 (n : Int) = bytesOf (BitVec.ofNat 32 n) 4 := by
    rw [bytesOfInt_eq]; exact congrArg (bytesOf · 4) (BitVec.ofInt_natCast _ _)
  simp only [List.getElem_map, ByteRel]
  exact List.getElem_of_eq e.symm _

/-- A pointer's eight fragments and the bytes of its target address. -/
theorem byteRel_frags {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t) :
    ∀ i (h : i < (ptrFrags p).length),
      ByteRel ta m (ptrFrags p)[i] ((bytesOf (BitVec.ofNat 64 t) 8)[i]'(by
        simp [ptrFrags, length_bytesOf] at h ⊢; omega)) := by
  intro i h
  simp only [ptrFrags, List.getElem_map, List.getElem_range, ByteRel]
  refine ⟨by simpa [ptrFrags] using h, t, hp, ?_⟩
  unfold addrByte; simp

/-- **The `va_list` bytes.** `va_start`'s bytes (`C.vaListBytes`) and the
flat ones (`Cfg.fvaListBytes`) are related, given the target addresses
of the two areas' pointers. -/
theorem vaListBytes_rel {vf : VaFrame} {O R : Nat} (hO : PtrTgt ta m (.blk vf.ovf vf.ovfOff .whole) O)
    (hR : PtrTgt ta m (.blk vf.reg 0 .whole) R) :
    ∃ hl : (Cfg.fvaListBytes vf.gp vf.fp O R).length = (C.vaListBytes vf).length,
      ∀ i (h : i < (C.vaListBytes vf).length),
        ByteRel ta m (C.vaListBytes vf)[i] ((Cfg.fvaListBytes vf.gp vf.fp O R)[i]'(hl ▸ h)) := by
  have l4 : ∀ n : Nat, (bytesOf (BitVec.ofNat 32 n) 4).length = ((C.bytesOfInt 4 n).map AByte.int).length := by
    intro n; simp [C.bytesOfInt, length_bytesOf]
  have l8 : ∀ (p : Ptr) (t : Nat), (bytesOf (BitVec.ofNat 64 t) 8).length = (ptrFrags p).length := by
    intro p t; simp [ptrFrags, length_bytesOf]
  obtain ⟨h1, r1⟩ := byteRel_append (l4 vf.gp) (l4 vf.fp) (byteRel_int4 vf.gp) (byteRel_int4 vf.fp)
  obtain ⟨h2, r2⟩ := byteRel_append h1 (l8 _ O) r1 (byteRel_frags hO)
  obtain ⟨h3, r3⟩ := byteRel_append h2 (l8 _ R) r2 (byteRel_frags hR)
  exact ⟨h3, r3⟩

/-- The block of a `va_list` structure (`Mem.Resolve`, as a store's). -/
theorem MemInv.va_loc (hI : MemInv ta m f) {q : Ptr} {t : Nat} {b : BlockId} {off : Nat} {blk : Block}
    (hp : PtrTgt ta m q t) (hres : m.Resolve (m.norm q) C.vaListSize 8 b off) (hb : m.blocks b = some blk) :
    ∃ a, blk.alive = true ∧ blk.isObject = true ∧ ta b = some a ∧ off + C.vaListSize ≤ blk.size ∧ t = a + off := by
  obtain ⟨blk', a, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve hp.norm hres
  rw [hb] at hb'; cases hb'
  exact ⟨a, hal, ho, hta, hoff, rfl⟩

/-- A `va_list` structure's bytes in the flat memory are mapped. -/
theorem MemInv.va_write (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a off : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : off + C.vaListSize ≤ blk.size) {ws : List (BitVec 8)} (hl : ws.length = C.vaListSize) :
    ∃ f', writeBytes f (a + off) ws = some f' := by
  refine writeBytes_some fun i hi => ?_
  obtain ⟨x, hx, -⟩ := hI.contents b blk a (off + i) hb hal ho hta (by omega)
  rw [← Nat.add_assoc] at hx; rw [hx]; rfl

/-- The source memory after `va_start`'s `va_list` write:
the commit, the bytes, the mark. -/
theorem vaSet_eq {q : Ptr} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (x : Bool) :
    ((m.commit q true).setAt b off bs).setLive b off x =
      ((m.commit q true).update b (Mem.setBytes blk off bs)).setLive b off x := by
  have hbc : (m.commit q true).blocks b = some blk := by simpa using hb
  unfold Mem.setAt; rw [hbc]

/-- **`va_start`'s memory.** Writing bytes related to the
flat ones to a `va_list` structure of a live object, and marking it,
keeps the invariant. -/
theorem MemInv.vaSet (hI : MemInv ta m f) {q : Ptr} {b : BlockId} {blk : Block} {a off : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    {bs : List AByte} {ws : List (BitVec 8)} (hlen : ws.length = bs.length) (hoff : off + bs.length ≤ blk.size)
    (hrel : ∀ i (h : i < bs.length), ByteRel ta m bs[i] (ws[i]'(hlen ▸ h))) (x : Bool)
    {f' : FMem} (hf' : ∀ j, f' j = if a + off ≤ j ∧ j < a + off + ws.length then ws[j - (a + off)]? else f j) :
    MemInv ta (((m.commit q true).setAt b off bs).setLive b off x) f' ∧
      MemExt ta ta m (((m.commit q true).setAt b off bs).setLive b off x) ∧
      Keeps m (((m.commit q true).setAt b off bs).setLive b off x) := by
  rw [vaSet_eq hb]
  have hIc : MemInv ta (m.commit q true) f := hI.commit q true
  have hbc : (m.commit q true).blocks b = some blk := by simpa using hb
  have hlec : MemExt ta ta m (m.commit q true) := MemExt.ofBlocks (by simp)
  have hu : MemExt ta ta (m.commit q true) ((m.commit q true).update b (Mem.setBytes blk off bs)) :=
    ⟨fun _ _ => rfl, fun b' blk' h => by
      by_cases hbb : b' = b
      · subst hbb; rw [hbc] at h; cases h; exact ⟨Mem.setBytes blk off bs, by simp, rfl, id⟩
      · exact ⟨blk', by simp [hbb, h], rfl, id⟩⟩
  refine ⟨(hIc.setBytes hbc hal ho hta hlen hoff (fun i hi => hlec.byteRel (hrel i hi)) hf').setLive b off x,
    (hlec.trans hu).trans (MemExt.ofBlocks rfl),
    ((Keeps.ofBlocks (by simp)).trans (Keeps.setBytes hbc off bs)).trans (Keeps.ofBlocks rfl)⟩

/-- `va_end`'s memory: the mark cleared in the source, the bytes kept,
and the flat memory unchanged. -/
theorem MemInv.vaEnd (hI : MemInv ta m f) (q : Ptr) (b : BlockId) (off : Nat) :
    MemInv ta ((m.commit q true).setLive b off false) f ∧
      MemExt ta ta m ((m.commit q true).setLive b off false) ∧
      Keeps m ((m.commit q true).setLive b off false) :=
  ⟨(hI.commit q true).setLive b off false, MemExt.ofBlocks (by simp [Mem.setLive]),
    Keeps.ofBlocks (by simp [Mem.setLive])⟩

/-- What `va_start` reads of a variadic activation (`VaAt`): the
function's variadic offsets are the frame's, and the two areas'
pointers target the flat frame's (`FrameLayout.vaOff`, the base). -/
def VaTgts (ta : TA) (m : Mem) (X : Cfg.Ctx) (a : Cfg.FAct) : Prop :=
  ∀ vf, X.va = some vf → ∃ r, a.fn.va = some (vf.gp, vf.fp, vf.ovfOff) ∧ a.fl.vaOff = some r ∧
    PtrTgt ta m (.blk vf.ovf vf.ovfOff .whole) (a.base + vf.ovfOff) ∧ PtrTgt ta m (.blk vf.reg 0 .whole) (a.base - r)

/-! ### Instructions -/

/-! ### Floating operations

The flat machine computes the x86 result of a floating operation
(`farithBits`, `fconvBits`), which is one of the results the source
permits (`X86Float.C.BinOp.eval_permitted`, `convertEval_permitted`,
`IEEEFloat.C.convertPermitted_self`). -/

theorem farith_permitted (op : FBin) (fm : FFmt) (x y : BitVec fm.bits) :
    FltArith fm op.op (fltVal fm x) (fltVal fm y) (fltVal fm (farithBits op fm x y)) := by
  have hop : fltBinOp op.op = some op.cop := by cases op <;> rfl
  cases fm
  · exact .f32 hop (X86Float.C.BinOp.eval_permitted IEEEFloat.Format.binary32_wf op.cop x y)
  · exact .f64 hop (X86Float.C.BinOp.eval_permitted IEEEFloat.Format.binary64_wf op.cop x y)

theorem fconv_permitted (fm fm' : FFmt) (x : BitVec fm.bits) :
    FltConv fm fm' (fltVal fm x) (fltVal fm' (fconvBits fm fm' x)) := by
  cases fm <;> cases fm'
  · exact .f32f32 (IEEEFloat.C.convertPermitted_self _)
  · exact .f32f64 (X86Float.C.convertEval_permitted IEEEFloat.Format.binary32 _ IEEEFloat.Format.binary64_wf (by decide) x)
  · exact .f64f32 (X86Float.C.convertEval_permitted IEEEFloat.Format.binary64 _ IEEEFloat.Format.binary32_wf (by decide) x)
  · exact .f64f64 (IEEEFloat.C.convertPermitted_self _)

theorem fltArith_fmt {fm : FFmt} {o : LeanCFrontend.Ast.ArithOp} {a b r : Val} (h : FltArith fm o a b r) :
    isFltOf fm a = true ∧ isFltOf fm b = true := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem fltConv_fmt {fm fm' : FFmt} {a r : Val} (h : FltConv fm fm' a r) : isFltOf fm a = true := by
  cases h <;> rfl

/-- **Instructions.** Whenever the source can execute an instruction
other than a call or a volatile access (`vol_instr_sim`), an atomic
operation or a `va_arg` (`Bridge.instr_sim_va`, Bridge/VaArgSim.lean, which
covers it), the flat machine executes it, and the source can make
a related step. -/
theorem instr_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel)
    (hWs : ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → W (x + i) = false)
    {i : Instr}
    (hVs : i.isEntryLoad = true → ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true →
      ta b = some x → ∀ i, i < blk.size → V (x + i) = false)
    (hva : VaTgts ta m X a) (hnva : i.isVaArg = false) {ρ₁ : Cfg.Temps} {m₁ : Mem}
    (hs : InstrStep X ρ i m ρ₁ m₁) :
    ∃ ρ' m' temps f', a.instr FL (fun x => R x || V x) W f i = some (temps, f') ∧
      InstrStep X ρ i m ρ' m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' ∧ TempsRel ta m' ρ' temps := by
  have ev := fun {t : Sty} (e : Expr t) {v : Val} (h : e.eval X ρ = some v) => eval_rel hsym hslot hρ e h
  cases hs with
  | @set t x e v _ he =>
    obtain ⟨xv, hx, hr⟩ := ev e he
    exact ⟨_, m, a.temps.set x xv, f, by simp [Cfg.FAct.instr, Cfg.FAct.eval, hx], .set he, hI,
      MemExt.refl _ _, Keeps.refl _, hρ.set x hr⟩
  | @load t x p al ch _ q b off m' v hp hL hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ : ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧
        blk.isObject = true ∧ ta b = some a ∧ off + (Cfg.chunkOf t).size ≤ blk.size ∧ tt = a + off := by
      cases ch
      · exact hI.load_loc htt hL
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
      · cases t with
        | ptr =>
          obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL)
          exact hI.load_loc (c := .fnPtr) htt hL₁
        | int w s => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.int w s)) _ _ _ _ _ _ from hL)
        | flt fm => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
    obtain ⟨ws, hread, m'', v', hL', hI', hext, hk, hv⟩ := hI.loadAt htt hL
    have htouch := hR.touches hb hal ho rfl hta hoff
    -- An `entry` read is of a slot, whose block may have volatile bits;
    -- its flat addresses miss the layout's volatile bytes `V` (`hVs`,
    -- from the slot's place in the stack). Any other read hits no
    -- volatile bit (`NoVolHit`), so misses `V` by `VolAt`.
    have hvt : Flat.touches V (a₀ + off) (Cfg.chunkOf t).size = false := by
      by_cases hc : ch = .entry
      · subst hc
        obtain ⟨s, hs⟩ := hnv
        simp only [Flat.touches, List.any_eq_false, List.mem_range]
        intro i hi
        rw [Nat.add_assoc, hVs rfl s b blk a₀ hs hb hal hta (off + i) (by omega)]
        simp
      · exact hV.touches hb hal ho hta hoff (hnv.noVolHit hc)
    refine ⟨_, m'', a.temps.set x (ofBytes t.width ws), f, ?_, .load hp hL' hnv, hI', hext, hk,
      (hρ.ext hext).set x hv⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, ← chunk_size, touches_or, htouch, hvt, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hread]
    rfl
  | @store t p e al _ q v b off m' hp he hS hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hwr, hta, hoff, rfl, hk⟩ := hI.store_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.store_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hvt := hV.touches hb hal ho hta hoff hnv
    have hW' := hW.touchesW hb hal ho hwr hta hoff
    refine ⟨ρ, _, a.temps, f', ?_, .store hp he hS hnv, hI', hext, hk, hρ.ext hext⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, touches_or, hR', hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl
  | @init t p e al _ q v b off m' s hp he hS hsl hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl, hk⟩ := hI.init_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.init_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hvt := hV.touches hb hal ho hta hoff hnv
    have hW' : Flat.touches W (a₀ + off) (Cfg.chunkOf t).size = false := by
      simp only [Flat.touches, List.any_eq_false, List.mem_range]
      intro i hi
      rw [Nat.add_assoc, hWs s b blk a₀ hsl hb hal hta (off + i) (by omega)]
      simp
    refine ⟨ρ, _, a.temps, f', ?_, .init hp he hS hsl hnv, hI', hext, hk, hρ.ext hext⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, touches_or, hR', hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl
  | @ptrAdd x p k _ q n q' whole scale hp hk hW hA =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    obtain ⟨xk, hxk, hrk⟩ := ev k hk
    have hxk' : xk = BitVec.ofInt 64 n := hrk.1
    obtain ⟨t', ht', he⟩ := hI.ptrAdd_tgt htt.norm hA
    have hm : (m.commitAdd q (ptrAddCommit whole (n * scale))).blocks = m.blocks := by simp
    refine ⟨_, _, a.temps.set x (BitVec.ofNat 64 t'), f, ?_, .ptrAdd hp hk hW hA, hI.commitAdd _ _,
      MemExt.ofBlocks hm, Keeps.ofBlocks hm,
      (hρ.ext (MemExt.ofBlocks hm)).set x (trel_ptr (PtrTgt.congr hm ht'))⟩
    have e2 : BitVec.ofNat 64 tt + (show BitVec 64 from xk) * BitVec.ofNat 64 scale = BitVec.ofNat 64 t' := by
      rw [← he, hxk', BitVec.ofInt_mul, BitVec.ofInt_natCast]
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxk, Option.bind_eq_bind, Option.bind_some]
    rw [e2]; rfl
  | @ptrEq x op p q _ pv qv r hop hp hq hE =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨t₁, ht₁, rfl⟩ := ptr_of_trel hra
    obtain ⟨xb, hxb, hrb⟩ := ev q hq
    obtain ⟨t₂, ht₂, rfl⟩ := ptr_of_trel hrb
    have l₁ := hI.lt_of_ptrTgt ht₁
    have l₂ := hI.lt_of_ptrTgt ht₂
    have hE' := hI.ptrEq ht₁.norm ht₂.norm hE
    have hI' := hI.observe ht₁.norm ht₂.norm
    have hm : (m.observe (m.norm pv) (m.norm qv) (decide (t₁ = t₂))).blocks = m.blocks := rfl
    have hc : (if decide (t₁ = t₂) = (op == .eq) then (1 : Int) else 0) =
        if Cfg.ptrCmpB op (BitVec.ofNat 64 t₁) (BitVec.ofNat 64 t₂) then 1 else 0 := by
      rw [Cfg.ptrCmpB_eq l₁ l₂ hop]; cases decide (t₁ = t₂) <;> cases (op == .eq) <;> rfl
    have hst := InstrStep.ptrEq (x := x) hop hp hq hE'
    rw [hc] at hst
    refine ⟨_, _, a.temps.set x (boolBits (Cfg.ptrCmpB op (BitVec.ofNat 64 t₁) (BitVec.ofNat 64 t₂))), f,
      ?_, hst, hI', MemExt.ofBlocks hm, Keeps.ofBlocks hm, (hρ.ext (MemExt.ofBlocks hm)).set x (trel_bool _)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxb, Option.bind_eq_bind, Option.bind_some]
    rfl
  | @ptrRel x op p q _ pv qv m' bk o₁ o₂ hop hp hq hO =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨t₁, ht₁, rfl⟩ := ptr_of_trel hra
    obtain ⟨xb, hxb, hrb⟩ := ev q hq
    obtain ⟨t₂, ht₂, rfl⟩ := ptr_of_trel hrb
    obtain ⟨a₀, -, rfl, rfl, l₁, l₂⟩ := hI.sameObj_tgt ht₁.norm ht₂.norm hO
    obtain ⟨hI', hm⟩ := hI.sameObj_mem hO
    have hst := InstrStep.ptrRel (x := x) hop hp hq hO
    rw [← Cfg.ptrCmpB_rel l₁ l₂ hop] at hst
    refine ⟨_, _, a.temps.set x (boolBits (Cfg.ptrCmpB op (BitVec.ofNat 64 (a₀ + o₁)) (BitVec.ofNat 64 (a₀ + o₂)))),
      f, ?_, hst, hI', MemExt.ofBlocks hm, Keeps.ofBlocks hm, (hρ.ext (MemExt.ofBlocks hm)).set x (trel_bool _)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxb, Option.bind_eq_bind, Option.bind_some]
    rfl
  | @ptrDiff x p q _ pv qv m' bk scale o₁ o₂ hp hq hO hsc hdv hfit =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨t₁, ht₁, rfl⟩ := ptr_of_trel hra
    obtain ⟨xb, hxb, hrb⟩ := ev q hq
    obtain ⟨t₂, ht₂, rfl⟩ := ptr_of_trel hrb
    obtain ⟨a₀, -, rfl, rfl, l₁, l₂⟩ := hI.sameObj_tgt ht₁.norm ht₂.norm hO
    obtain ⟨hI', hm⟩ := hI.sameObj_mem hO
    have hd : (((a₀ + o₁ : Nat) : Int) - ((a₀ + o₂ : Nat) : Int)) = (o₁ : Int) - o₂ := by omega
    refine ⟨_, _, a.temps.set x (BitVec.ofInt 64 (((o₁ : Int) - o₂) / scale)), f, ?_,
      .ptrDiff hp hq hO hsc hdv hfit, hI', MemExt.ofBlocks hm, Keeps.ofBlocks hm,
      (hρ.ext (MemExt.ofBlocks hm)).set x (trel_int (w := .b64) (s := true) hfit)⟩
    have hs0 : scale ≠ 0 := by omega
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxb, Option.bind_eq_bind, Option.bind_some, ofNat_toNat l₁,
      ofNat_toNat l₂, hs0, ↓reduceIte, hd]
    rfl
  | @ptrToInt w s x p _ pv m' a' hp hl hP hfit =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨m'', hP', hI', hg, -⟩ := hI.ptrToInt_exists htt.norm hl
    have hf : Sty.IntFits w s tt := by have := hfit _ _ hP'; rwa [ofNat_toNat hlt] at this
    have hst := InstrStep.ptrToInt (x := x) hp hl hP' hfit
    rw [ofNat_toNat hlt] at hst
    have hw64 : w.n ≤ 64 := by cases w <;> decide
    have hv : TRel ta m'' (.int w s) (.int tt) ((BitVec.ofNat 64 tt).setWidth w.n) := by
      rw [BitVec.setWidth_ofNat_of_le hw64, ← BitVec.ofInt_natCast]
      exact trel_int hf
    refine ⟨_, _, a.temps.set x ((BitVec.ofNat 64 tt).setWidth w.n), f, ?_, hst, hI',
      hg.memExt ta, Keeps.ofGrow hg, (hρ.ext (hg.memExt ta)).set x hv⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some]
    rfl
  | @intToPtr w s x e _ v q he hq =>
    obtain ⟨xe, hxe, hre⟩ := ev e he
    have hiv : ival s xe = v := hre.2.1 v rfl
    have ht := hI.intToPtr_tgt hq
    have hm : m.bumpAmb.blocks = m.blocks := rfl
    have e2 : BitVec.ofInt 64 v = BitVec.ofNat 64 (BitVec.ofInt 64 v).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨_, _, a.temps.set x (BitVec.ofInt 64 v), f, ?_, .intToPtr he hq, hI.bumpAmb,
      MemExt.ofBlocks hm, Keeps.ofBlocks hm, (hρ.ext (MemExt.ofBlocks hm)).set x ?_⟩
    · simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxe, Option.bind_eq_bind, Option.bind_some, hiv]
      rfl
    · rw [e2]; exact trel_ptr (PtrTgt.congr hm ht)
  | @ptrTruth x p _ v b hp ht =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    have key : (xa != 0) = b := by
      cases v with
      | ptr q =>
        obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
        have hlt := hI.lt_of_ptrTgt htt
        rw [hI.ptrTruth_tgt htt.norm ht]
        by_cases h0 : tt = 0
        · subst h0; simp
        · have : BitVec.ofNat 64 tt ≠ 0 := fun h => h0 (by
            have := congrArg BitVec.toNat h; rwa [ofNat_toNat hlt] at this)
          simp only [h0, ne_eq, decide_false, decide_not, Bool.not_false, bne_iff_ne]
          exact this
      | int i => exact (hra.2.1 i rfl).elim
      | f32 _ => exact absurd hra.2.2.2 (by simp [FltOk])
      | f64 _ => exact absurd hra.2.2.2 (by simp [FltOk])
      | c32 _ _ | c64 _ _ => exact hra.2.2.2.elim
      | undef => simp [truth] at ht
      | mixed => simp [truth] at ht
      | void => simp [truth] at ht
      | agg => simp [truth] at ht
    refine ⟨_, m, a.temps.set x (boolBits b), f, ?_, .ptrTruth hp ht, hI, MemExt.refl _ _,
      Keeps.refl _, hρ.set x (trel_bool b)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, key]
    rfl
  | @copy d s _ pd ps bd od bs os blkd blks n pad hpos hpadn hpd hps hRd hRs hbd hwr hbs hov hnvd hnvs =>
    obtain ⟨xd, hxd, hrd⟩ := ev d hpd
    obtain ⟨td, htd, rfl⟩ := ptr_of_trel hrd
    obtain ⟨xs, hxs, hrs⟩ := ev s hps
    obtain ⟨ts, hts, rfl⟩ := ptr_of_trel hrs
    obtain ⟨blkd', ad, hbd', hald, hod, htad, hoffd, rfl⟩ := hI.resolve htd.norm hRd
    rw [hbd] at hbd'; cases hbd'
    obtain ⟨blks', as, hbs', hals, hos, htas, hoffs, rfl⟩ := hI.resolve hts.norm hRs
    rw [hbs] at hbs'; cases hbs'
    have hB : Mem.addrBound < 2 ^ 64 := by unfold Mem.addrBound; decide
    obtain ⟨ad', htad', -, -, hbndd⟩ := hI.placed bd blkd hbd
    rw [htad] at htad'; cases htad'
    obtain ⟨as', htas', -, -, hbnds⟩ := hI.placed bs blks hbs
    rw [htas] at htas'; cases htas'
    have hdisj : ∀ i < n, ∀ j < i, as + os + i ≠ ad + od + j := by
      by_cases hbb : bd = bs
      · subst hbb; rw [htad] at htas; cases htas
        rcases hov with h | h | h | h
        · exact absurd rfl h
        · intro i hi j hj; omega
        · intro i hi j hj; omega
        · intro i hi j hj; omega
      · have := hI.disjoint bd bs blkd blks ad as hbb hbd hbs htad htas
          (overlap_of_alive ((hI.aliveIff bd blkd hbd).1 hald) ((hI.aliveIff bs blks hbs).1 hals))
        intro i hi j hj; omega
    have hok : ∀ i < n, (R (as + os + i) || V (as + os + i)) = false ∧
        (R (ad + od + i) || V (ad + od + i)) = false ∧ W (ad + od + i) = false ∧
        (f (ad + od + i)).isSome ∧ (f (as + os + i)).isSome := by
      intro i hi
      obtain ⟨w₁, hw₁, -⟩ := hI.contents bd blkd ad (od + i) hbd hald hod htad (by omega)
      obtain ⟨w₂, hw₂, -⟩ := hI.contents bs blks as (os + i) hbs hals hos htas (by omega)
      rw [hV.byte hbs hals hos htas hoffs hnvs hi, hV.byte hbd hald hod htad hoffd hnvd hi,
        Nat.add_assoc, Nat.add_assoc]
      exact ⟨by rw [hR bs blks as (os + i) hbs hals hos rfl htas (by omega)]; rfl,
        by rw [hR bd blkd ad (od + i) hbd hald hod rfl htad (by omega)]; rfl,
        hW bd blkd ad (od + i) hbd hald hod (wSel_of_writableBytes hwr (by omega) hoffd) htad (by omega),
        by rw [hw₁]; rfl, by rw [hw₂]; rfl⟩
    obtain ⟨f', hc, hf'⟩ := copyBytes_spec (R := fun x => R x || V x) (W := W) (f := f) (by omega) (by omega)
      hok hdisj
    -- The padding offsets, all below `n`, are zeroed after the copy.
    obtain ⟨f'', hz, hf''⟩ := zeroBytes_spec (R := fun x => R x || V x) (W := W) (d := ad + od) pad f'
      fun o ho => by
        have hon := hpadn o ho
        obtain ⟨-, a2, a3, -, a5⟩ := hok o hon
        refine ⟨by omega, a2, a3, ?_⟩
        rw [hf' _, if_pos (by omega)]
        rw [show as + os + (ad + od + o - (ad + od)) = as + os + o by omega]; exact a5
    obtain ⟨ws, hread⟩ := hI.read_some hbs hals hos htas hoffs
    obtain ⟨hl, hrel⟩ := hI.read_rel hbs hals hos htas hoffs hread
    obtain ⟨hl', hall⟩ := readBytes_spec hread
    let ws' : List (BitVec 8) := ws.mapIdx fun i w => if i ∈ pad then 0 else w
    have hl₂ : ws'.length = ws.length := by simp [ws']
    let mc := (m.commit pd true).commit ps true
    have hmc : mc.blocks = m.blocks := by simp [mc]
    have hlec : MemExt ta ta m mc := MemExt.ofBlocks hmc
    have hbc : mc.blocks bd = some blkd := by rw [hmc]; exact hbd
    have hIc : MemInv ta mc f := (hI.commit pd true).commit ps true
    have hlen : (zeroPad pad (Mem.getBytes blks os n)).length = n := by simp [Mem.getBytes]
    have hI' := hIc.setBytes (bs := zeroPad pad (Mem.getBytes blks os n)) (ws := ws') hbc hald hod htad
      (by rw [hl₂, hl, hlen])
      (by rw [hlen]; exact hoffd)
      (fun i hi => by
        rw [hlen] at hi
        have e : (zeroPad pad (Mem.getBytes blks os n))[i] =
            if i ∈ pad then .int 0 else blks.contents (os + i) := by
          simp [zeroPad, Mem.getBytes]
        have e' : ws'[i]'(by rw [hl₂, hl]; exact hi) = if i ∈ pad then 0 else ws[i]'(by rw [hl]; exact hi) := by
          simp [ws']
        rw [e, e']
        split
        · rfl
        · exact hlec.byteRel (hrel i hi))
      (f' := f'') (fun j => by
        rw [hf'' j, hf' j, hl₂, hl]
        by_cases hj : ad + od ≤ j ∧ j < ad + od + n
        · rw [ite_eq_left hj, List.getElem?_eq_getElem (by rw [hl₂, hl]; omega)]
          have e' : ws'[j - (ad + od)]'(by rw [hl₂, hl]; omega) =
              if j - (ad + od) ∈ pad then 0 else ws[j - (ad + od)]'(by rw [hl]; omega) := by
            simp [ws']
          rw [e']
          by_cases hp : j - (ad + od) ∈ pad
          · rw [ite_eq_left ⟨_, hp, by omega⟩, ite_eq_left hp, ite_eq_left hj]
          · rw [ite_eq_right (by rintro ⟨o, ho, rfl⟩; exact hp (by simpa using ho)), ite_eq_right hp, ite_eq_left hj,
              hall _ (by omega)]
        · rw [ite_eq_right (by rintro ⟨o, ho, rfl⟩; exact hj ⟨by omega, by have := hpadn o ho; omega⟩),
            ite_eq_right hj, ite_eq_right hj])
    have hext : MemExt ta ta m (mc.update bd (Mem.setBytes blkd od (zeroPad pad (Mem.getBytes blks os n)))) :=
      hlec.trans (memExt_update hbc rfl id)
    refine ⟨ρ, _, a.temps, f'', ?_, .copy hpos hpadn hpd hps hRd hRs hbd hwr hbs hov hnvd hnvs, hI', hext,
      (Keeps.ofBlocks hmc).trans (Keeps.setBytes hbc od _), hρ.ext hext⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxd, hxs, Option.bind_eq_bind, Option.bind_some, hc, hz]
    rfl
  | @copyZero d s _ pd ps bd bs _ _ hpd hps hZd hZs =>
    obtain ⟨xd, hxd, -⟩ := ev d hpd
    obtain ⟨xs, hxs, -⟩ := ev s hps
    have hb := hZs.blocks.trans hZd.blocks
    refine ⟨ρ, _, a.temps, f, ?_, .copyZero hpd hps hZd hZs, (hI.zeroPick hZd).zeroPick hZs,
      MemExt.ofBlocks hb, Keeps.ofBlocks hb, hρ.ext (MemExt.ofBlocks hb)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxd, hxs, Option.bind_eq_bind, Option.bind_some, Cfg.copyBytes,
      Cfg.copyPieces]
    rfl
  | @farith fm x op pa pb _ va vb r ha hb hA =>
    obtain ⟨xa, hxa, hra⟩ := ev pa ha
    obtain ⟨xb, hxb, hrb⟩ := ev pb hb
    have hf := fltArith_fmt hA
    have hA' : FltArith fm op.op va vb (fltVal fm (farithBits op fm xa xb)) := by
      rw [trel_flt_eq hra hf.1, trel_flt_eq hrb hf.2]; exact farith_permitted op fm xa xb
    exact ⟨_, m, a.temps.set x (farithBits op fm xa xb), f,
      by simp [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxb], .farith ha hb hA', hI, MemExt.refl _ _,
      Keeps.refl _, hρ.set x (trel_fltVal fm _)⟩
  | @fconv fm fm' x pa _ va r ha hC =>
    obtain ⟨xa, hxa, hra⟩ := ev pa ha
    have hC' : FltConv fm fm' va (fltVal fm' (fconvBits fm fm' xa)) := by
      rw [trel_flt_eq hra (fltConv_fmt hC)]; exact fconv_permitted fm fm' xa
    exact ⟨_, m, a.temps.set x (fconvBits fm fm' xa), f,
      by simp [Cfg.FAct.instr, Cfg.FAct.eval, hxa], .fconv ha hC', hI, MemExt.refl _ _,
      Keeps.refl _, hρ.set x (trel_fltVal fm' _)⟩
  | @ptrAddDyn x p w s k sub stride _ q n sz q' hp hk hst hA =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    obtain ⟨xk, hxk, hrk⟩ := ev k hk
    have hik : ival s xk = n := hrk.2.1 n rfl
    obtain ⟨xs, hxs, hrs⟩ := ev stride hst
    have his : ((xs.toNat : Nat) : Int) = sz := hrs.2.1 sz rfl
    obtain ⟨t', ht', he⟩ := hI.ptrAdd_tgt htt.norm hA
    have hm : (m.commitAdd q ((if sub then -n else n) * sz)).blocks = m.blocks := by simp
    refine ⟨_, _, a.temps.set x (BitVec.ofNat 64 t'), f, ?_, .ptrAddDyn hp hk hst hA, hI.commitAdd _ _,
      MemExt.ofBlocks hm, Keeps.ofBlocks hm,
      (hρ.ext (MemExt.ofBlocks hm)).set x (trel_ptr (PtrTgt.congr hm ht'))⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxk, hxs, Option.bind_eq_bind, Option.bind_some, hik, his]
    rw [he]; rfl
  | @ptrDiffDyn x p q stride _ pv qv m' bk sz o₁ o₂ hp hq hst hO hpos hdv hfit =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨t₁, ht₁, rfl⟩ := ptr_of_trel hra
    obtain ⟨xb, hxb, hrb⟩ := ev q hq
    obtain ⟨t₂, ht₂, rfl⟩ := ptr_of_trel hrb
    obtain ⟨xs, hxs, hrs⟩ := ev stride hst
    have his : ((xs.toNat : Nat) : Int) = sz := hrs.2.1 sz rfl
    obtain ⟨a₀, -, rfl, rfl, l₁, l₂⟩ := hI.sameObj_tgt ht₁.norm ht₂.norm hO
    obtain ⟨hI', hm⟩ := hI.sameObj_mem hO
    have hd : (((a₀ + o₁ : Nat) : Int) - ((a₀ + o₂ : Nat) : Int)) = (o₁ : Int) - o₂ := by omega
    refine ⟨_, _, a.temps.set x (BitVec.ofInt 64 (((o₁ : Int) - o₂) / sz)), f, ?_,
      .ptrDiffDyn hp hq hst hO hpos hdv hfit, hI', MemExt.ofBlocks hm, Keeps.ofBlocks hm,
      (hρ.ext (MemExt.ofBlocks hm)).set x (trel_int (w := .b64) (s := true) hfit)⟩
    have hs0 : xs.toNat ≠ 0 := by omega
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxb, hxs, Option.bind_eq_bind, Option.bind_some, ofNat_toNat l₁,
      ofNat_toNat l₂, hs0, ↓reduceIte, hd, his]
    rfl
  -- A bit-field access (docs/design/BITFIELDS.md, section 2): the flat machine reads the bytes that
  -- hold the field (`C.bfCoverOff`, `C.bfCoverLen`), which the source's
  -- read gives (`MemInv.bfRead_sim`), and a store writes back their merge
  -- with the new value, which the source's write gives
  -- (`MemInv.bfWrite_sim`; an indeterminate value lets the source write
  -- the flat machine's, `bfMerge_bfWrap`).
  | @bfload w s x p bf sz _ q b o m' v hok hfit hp hRs hnv _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.resolve htt.norm hRs
    have hoff' : o + bfCoverOff bf + bfCoverLen bf ≤ blk.size := by have := hok.2; omega
    have h64 : a₀ + o + bfCoverOff bf + bfCoverLen bf ≤ 2 ^ 64 := by
      obtain ⟨a', hta', -, -, hbnd⟩ := hI.placed b blk hb
      rw [hta] at hta'; cases hta'
      unfold Mem.addrBound at hbnd; omega
    have hbc : (m.commit q true).blocks b = some blk := by simpa using hb
    obtain ⟨ws, hread⟩ := hI.read_some (off := o + bfCoverOff bf) (n := bfCoverLen bf) hb hal ho hta (by omega)
    obtain ⟨m'', hBR, hI', hg, hints⟩ := (hI.commit q true).bfRead_sim hbc hal ho hta hoff' hread
    have hext : MemExt ta ta m m'' := (MemExt.ofBlocks (by simp)).trans (hg.memExt ta)
    have hk : Keeps m m'' := (Keeps.ofBlocks (by simp)).trans (Keeps.ofGrow hg)
    have htouch := hR.touches hb hal ho rfl hta (off := o + bfCoverOff bf) (n := bfCoverLen bf) (by omega)
    have hvt := hV.touches hb hal ho hta (by omega) hnv
    have hv : TRel ta m'' (.int w s) (bfVal bf (m''.intBytes (Mem.bfBytes blk bf o)))
        (BitVec.ofInt w.n (bfValue bf ws)) := by
      cases hib : m''.intBytes (Mem.bfBytes blk bf o) with
      | some ints => rw [hints ints hib]; exact trel_int (hfit ws)
      | none => exact ⟨trivial, fun _ e => (by cases e), fun _ e => (by cases e), trivial⟩
    refine ⟨_, m'', a.temps.set x (BitVec.ofInt w.n (bfValue bf ws)), f, ?_, .bfload hok hfit hp hRs hnv hBR,
      hI', hext, hk, (hρ.ext hext).set x hv⟩
    rw [← Nat.add_assoc] at htouch hvt hread
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt, h64,
      Cfg.loadBytes, touches_or, htouch, hvt, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hread]
    rfl
  | @bfstore w s p e bf sz _ q b o blk v x m' hok hp he hsv hRs hb hwr hnv _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk', a₀, hb', hal, ho, hta, hoff, rfl⟩ := hI.resolve htt.norm hRs
    rw [hb] at hb'; cases hb'
    have hoff' : o + bfCoverOff bf + bfCoverLen bf ≤ blk.size := by have := hok.2; omega
    have h64 : a₀ + o + bfCoverOff bf + bfCoverLen bf ≤ 2 ^ 64 := by
      obtain ⟨a', hta', -, -, hbnd⟩ := hI.placed b blk hb
      rw [hta] at hta'; cases hta'
      unfold Mem.addrBound at hbnd; omega
    have hbc : (m.commit q true).blocks b = some blk := by simpa using hb
    obtain ⟨ws, hread⟩ := hI.read_some (off := o + bfCoverOff bf) (n := bfCoverLen bf) hb hal ho hta (by omega)
    obtain ⟨hl, hall⟩ := readBytes_spec hread
    obtain ⟨x', hsv', hx'⟩ : ∃ x', BFStoreVal bf v x' ∧ bfMerge bf ws x' = bfMerge bf ws (ival s xv) := by
      rcases hsv with rfl | ⟨hi, -⟩
      · exact ⟨x, .inl rfl, by rw [hrv.2.1 x rfl]⟩
      · exact ⟨bfWrap bf (ival s xv), .inr ⟨hi, bfWrap_bfWrap _ _⟩, bfMerge_bfWrap _ _ _⟩
    obtain ⟨f', hw⟩ := writeBytes_some (f := f) (a := a₀ + (o + bfCoverOff bf)) (ws := bfMerge bf ws (ival s xv))
      fun i hi => by rw [hall i (by simp at hi; omega)]; rfl
    obtain ⟨m'', hBW, hI', hext, hk⟩ := (hI.commit q true).bfWrite_sim hbc hal ho hta hoff' hread x' (hx' ▸ hw)
    have hext' : MemExt ta ta m m'' := (MemExt.ofBlocks (by simp)).trans hext
    have hk' : Keeps m m'' := (Keeps.ofBlocks (by simp)).trans hk
    have htouch := hR.touches hb hal ho rfl hta (off := o + bfCoverOff bf) (n := bfCoverLen bf) (by omega)
    have hvt := hV.touches hb hal ho hta (by omega) hnv
    have hW' := hW.touches hb hal ho (wSel_of_bfWritable hwr hok.1 (by have := bfCoverLen_pos hok.1; omega)) hta
      (off := o + bfCoverOff bf) (n := bfCoverLen bf) (by omega)
    refine ⟨ρ, m'', a.temps, f', ?_, .bfstore hok hp he hsv' hRs hb hwr hnv hBW, hI', hext', hk', hρ.ext hext'⟩
    rw [← Nat.add_assoc] at htouch hvt hread hW' hw
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt, h64,
      Cfg.loadBytes, Cfg.storeBytes, length_bfMerge, hl, touches_or, htouch, hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hread, hw]
    rfl
  | @bfinit w s p e bf sz _ q b o v x m' sl hok hp he hsv hRs hsl hnv _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.resolve htt.norm hRs
    have hoff' : o + bfCoverOff bf + bfCoverLen bf ≤ blk.size := by have := hok.2; omega
    have h64 : a₀ + o + bfCoverOff bf + bfCoverLen bf ≤ 2 ^ 64 := by
      obtain ⟨a', hta', -, -, hbnd⟩ := hI.placed b blk hb
      rw [hta] at hta'; cases hta'
      unfold Mem.addrBound at hbnd; omega
    have hbc : (m.commit q true).blocks b = some blk := by simpa using hb
    obtain ⟨ws, hread⟩ := hI.read_some (off := o + bfCoverOff bf) (n := bfCoverLen bf) hb hal ho hta (by omega)
    obtain ⟨hl, hall⟩ := readBytes_spec hread
    obtain ⟨x', hsv', hx'⟩ : ∃ x', BFStoreVal bf v x' ∧ bfMerge bf ws x' = bfMerge bf ws (ival s xv) := by
      rcases hsv with rfl | ⟨hi, -⟩
      · exact ⟨x, .inl rfl, by rw [hrv.2.1 x rfl]⟩
      · exact ⟨bfWrap bf (ival s xv), .inr ⟨hi, bfWrap_bfWrap _ _⟩, bfMerge_bfWrap _ _ _⟩
    obtain ⟨f', hw⟩ := writeBytes_some (f := f) (a := a₀ + (o + bfCoverOff bf)) (ws := bfMerge bf ws (ival s xv))
      fun i hi => by rw [hall i (by simp at hi; omega)]; rfl
    obtain ⟨m'', hBW, hI', hext, hk⟩ := (hI.commit q true).bfWrite_sim hbc hal ho hta hoff' hread x' (hx' ▸ hw)
    have hext' : MemExt ta ta m m'' := (MemExt.ofBlocks (by simp)).trans hext
    have hk' : Keeps m m'' := (Keeps.ofBlocks (by simp)).trans hk
    have htouch := hR.touches hb hal ho rfl hta (off := o + bfCoverOff bf) (n := bfCoverLen bf) (by omega)
    have hvt := hV.touches hb hal ho hta (by omega) hnv
    have hW' : Flat.touches W (a₀ + o + bfCoverOff bf) (bfCoverLen bf) = false := by
      simp only [Flat.touches, List.any_eq_false, List.mem_range]
      intro i hi
      rw [Nat.add_assoc, Nat.add_assoc, hWs sl b blk a₀ hsl hb hal hta (o + (bfCoverOff bf + i)) (by omega)]
      simp
    refine ⟨ρ, m'', a.temps, f', ?_, .bfinit hok hp he hsv' hRs hsl hnv hBW, hI', hext', hk', hρ.ext hext'⟩
    rw [← Nat.add_assoc] at htouch hvt hread hw
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt, h64,
      Cfg.loadBytes, Cfg.storeBytes, length_bfMerge, hl, touches_or, htouch, hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hread, hw]
    rfl
  -- The atomic operations (docs/design/ATOMICS.md, PR A2): with one
  -- thread, an atomic load is a load at `aChunk` (`MemInv.aload`) and an
  -- atomic store a store; a fence changes nothing.
  | @aload t x p al o ch _ q b off m' v hp hL hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ : ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧
        blk.isObject = true ∧ ta b = some a ∧ off + (Cfg.chunkOf t).size ≤ blk.size ∧ tt = a + off := by
      cases ch
      · exact hI.load_loc htt hL
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
      · cases t with
        | ptr =>
          obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL)
          exact hI.load_loc (c := .fnPtr) htt hL₁
        | int w s => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.int w s)) _ _ _ _ _ _ from hL)
        | flt fm => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
    obtain ⟨ws, hread, m'', v', hL', hI', hext, hk, hv⟩ := hI.loadAt htt hL
    have htouch := hR.touches hb hal ho rfl hta hoff
    have hvt := hV.touches hb hal ho hta hoff hnv
    refine ⟨_, m'', a.temps.set x (ofBytes t.width ws), f, ?_, .aload hp hL' hnv, hI', hext, hk,
      (hρ.ext hext).set x hv⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, ← chunk_size, touches_or, htouch, hvt, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hread]
    rfl
  | @astore t p e al o _ q v b off m' hp he hS hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hwr, hta, hoff, rfl, hk⟩ := hI.store_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.store_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hvt := hV.touches hb hal ho hta hoff hnv
    have hW' := hW.touchesW hb hal ho hwr hta hoff
    refine ⟨ρ, _, a.temps, f', ?_, .astore hp he hS hnv, hI', hext, hk, hρ.ext hext⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, touches_or, hR', hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl
  -- A read-modify-write: the load the flat bytes give (`MemInv.aload`),
  -- whose old value is an integer wherever the source's is
  -- (`load_int_again`), then the store of the new value in the memory it
  -- leaves (`store_after_load`), which the flat word relates to
  -- (`armw_value`).
  | @armw t op x p e al o ch _ q y b off m₁ v z m₂ hp he hL hA hS hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ : ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧
        blk.isObject = true ∧ ta b = some a ∧ off + (Cfg.chunkOf t).size ≤ blk.size ∧ tt = a + off := by
      cases ch
      · exact hI.load_loc htt hL
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
      · cases t with
        | ptr =>
          obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL)
          exact hI.load_loc (c := .fnPtr) htt hL₁
        | int w s => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.int w s)) _ _ _ _ _ _ from hL)
        | flt fm => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
    obtain ⟨ws, hread, m₁', v', hL', hI₁, hext₁, hk₁, hv'⟩ := hI.loadAt htt hL
    -- The old value is an integer again where the source's is
    -- (`loadAt_int_again`, picks included).
    have hint : ∀ a, v = .int a → ∃ a', v' = .int a' := by
      intro a hva
      subst hva
      cases t with
      | int w s =>
        have hLi : LoadAt ch m (.int w.bytes s) al q b off m₁ (.int a) := hL
        have hLi' : LoadAt ch m (.int w.bytes s) al q b off m₁' v' := hL'
        refine loadAt_int_again (ta := ta) hLi hLi' fun blk' hb' p' j hp' => ?_
        rw [hb] at hb'; cases hb'
        have hIc : MemInv ta (m.commit q true) f := hI.commit q true
        have hoff' : off + (Chunk.int w.bytes s).size ≤ blk.size := hoff
        have hread' : readBytes f (a₀ + off) (Chunk.int w.bytes s).size = some ws := hread
        obtain ⟨hl, hrel⟩ := hIc.read_rel (by simpa using hb) hal ho hta hoff' hread'
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hp'
        have hlen : (Mem.getBytes blk off (Chunk.int w.bytes s).size).length = (Chunk.int w.bytes s).size := by
          simp [Mem.getBytes]
        have := hrel i (by omega)
        have hgi' : blk.contents (off + i) = .frag p' j := by
          rw [← hgi]; simp [Mem.getBytes]
        rw [hgi'] at this
        obtain ⟨-, t', ht', -⟩ := this
        exact ⟨t', ht'⟩
      | ptr =>
        cases ch
        · exact (load_ptr_not_int hL).elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases h)
            (fun h => fun e => load_ptr_not_int (e ▸ h)) (show Mem.LoadV m (Cfg.chunkOf .ptr) _ _ _ _ _ _ from hL) rfl).elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases h)
            (fun h => fun e => by rcases load_fn_val h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [e] at h' <;> cases h')
            (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL) rfl).elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases h)
            (fun h => fun e => load_ptr_not_int (e ▸ h)) (show Mem.LoadV m (Cfg.chunkOf .ptr) _ _ _ _ _ _ from hL) rfl).elim
      | flt fm =>
        have hP : ∀ {m₀ m₀' : Mem} {v₀ : Val}, m₀.Load (Cfg.chunkOf (.flt fm)) al q b off m₀' v₀ → v₀ ≠ .int a :=
          fun h => (load_flt_val h).1 a
        cases ch
        · exact (load_flt_val hL).1 a rfl |>.elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases fm <;> cases h) hP hL rfl).elim
        · exact (load_flt_val (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)).1 a rfl |>.elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases fm <;> cases h) hP hL rfl).elim
    obtain ⟨z', hA', hz'⟩ := armw_value hA hint hv' (hrv.ext hext₁)
    have htt₁ : PtrTgt ta m₁' q (a₀ + off) := hext₁.ptrTgt htt
    -- The store, in the memory the flat-matching load leaves.
    have henc : ∃ bs, Mem.encode (Cfg.chunkOf t) z' = some bs := by
      cases op
      case xchg =>
        cases hA; cases hA'
        cases hS with | mk _ _ _ he => exact ⟨_, he⟩
      all_goals
        cases t with
        | int w s =>
          cases v' <;> simp [ARmwOp.apply] at hA'
          cases y <;> simp at hA'
          subst hA'; exact ⟨_, rfl⟩
        | _ => cases v' <;> cases y <;> simp [ARmwOp.apply] at hA'
    obtain ⟨bs, henc⟩ := henc
    obtain ⟨m₂', hS'⟩ := store_after_loadAt (chunk_size_pos t) rfl hL hS hL' hI₁.bounded henc
    obtain ⟨blk', a₀', hb', hal', ho', hwr', hta', hoff', hat', hk₂⟩ := hI₁.store_loc htt₁ hS'
    obtain ⟨f', hw, hI₂, hext₂⟩ := hI₁.store_n (chunk_ne_bool t) (width_eq t) htt₁ hz' hS'
    have htouch := hR.touches hb hal ho rfl hta hoff
    have hvt := hV.touches hb hal ho hta hoff hnv
    have hW' := (hW.keeps hk₁ (fun _ _ => rfl)).touchesW hb' hal' ho' hwr' hta' hoff'
    rw [← hat'] at hW'
    refine ⟨_, m₂', a.temps.set x (ofBytes t.width ws), f', ?_, .armw hp he hL' hA' hS' hnv, hI₂,
      hext₁.trans hext₂, hk₁.trans hk₂, (hρ.ext (hext₁.trans hext₂)).set x (hv'.ext hext₂)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, Cfg.storeBytes, length_bytesOf, ← chunk_size, touches_or, htouch, hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hread, hw]
    rfl
  | afence => exact ⟨ρ, m, a.temps, f, rfl, .afence, hI, MemExt.refl _ _, Keeps.refl _, hρ⟩
  | asfence => exact ⟨ρ, m, a.temps, f, rfl, .asfence, hI, MemExt.refl _ _, Keeps.refl _, hρ⟩
  -- `va_arg`: `Bridge.vaArg_sim` (Bridge/VaArgSim.lean, after the
  -- placement lemmas this file's lemmas build), by `instr_sim_va`.
  | vaArgReg | vaArgOvf | vaArgSse | vaArgSseOvf => simp [Instr.isVaArg] at hnva
  -- `va_start`: a store of the related `va_list` bytes (`vaListBytes_rel`).
  | @vaStart p _ q vf b off blk hvf hp hres hb hwr hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨r, hfv, hr, hO, hRp⟩ := hva vf hvf
    obtain ⟨a₀, hal, ho, hta, hoff, rfl⟩ := hI.va_loc htt hres hb
    obtain ⟨hl, hrel⟩ := vaListBytes_rel hO hRp
    have hl24 : (Cfg.fvaListBytes vf.gp vf.fp (a.base + vf.ovfOff) (a.base - r)).length = C.vaListSize := by
      simp [Cfg.fvaListBytes, length_bytesOf, C.vaListSize]
    obtain ⟨f', hw⟩ := hI.va_write hb hal ho hta hoff hl24
    have hlb : (C.vaListBytes vf).length = C.vaListSize := hl.symm.trans hl24
    obtain ⟨hI', hext, hk⟩ := hI.vaSet (q := q) hb hal ho hta hl (by rw [hlb]; exact hoff) hrel true
      (writeBytes_eq hw)
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hvt := hV.touches hb hal ho hta hoff hnv
    have hW' := hW.touchesW hb hal ho hwr hta hoff
    -- The structure lies below `addrBound`, so its 24 bytes do not wrap.
    obtain ⟨a', hta', -, -, hbnd⟩ := hI.placed b blk hb
    rw [hta] at hta'; cases hta'
    have h64 : a₀ + off + 24 ≤ 2 ^ 64 := by
      unfold Mem.addrBound at hbnd; simp only [C.vaListSize] at hoff; omega
    refine ⟨ρ, _, a.temps, f', ?_, .vaStart hvf hp hres hb hwr hnv, hI', hext, hk, hρ.ext hext⟩
    simp only [Cfg.FAct.instr, hfv, hr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, hl24, touches_or, hR', hvt, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw, h64]
    rfl
  -- `va_end`: the mark cleared in the source, nothing in the flat memory.
  | @vaEnd p _ q b off blk hp hres hb hwr hlive =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    obtain ⟨hI', hext, hk⟩ := hI.vaEnd q b off
    exact ⟨ρ, _, a.temps, f, rfl, .vaEnd hp hres hb hwr hlive, hI', hext, hk, hρ.ext hext⟩
  -- `va_copy`: the source's 24 bytes read whole, then written at the
  -- destination, which is marked; both pointers' resolutions committed.
  | @vaCopy d s _ qd qs bs os sblk bd od dblk hpd hps hRs hbs hRd hbd hwr hnvs hnvd =>
    obtain ⟨xd, hxd, hrd⟩ := ev d hpd
    obtain ⟨td, htd, rfl⟩ := ptr_of_trel hrd
    obtain ⟨xs, hxs, hrs⟩ := ev s hps
    obtain ⟨ts, hts, rfl⟩ := ptr_of_trel hrs
    have hltd := hI.lt_of_ptrTgt htd
    have hlts := hI.lt_of_ptrTgt hts
    obtain ⟨ad, hald, hod, htad, hoffd, rfl⟩ := hI.va_loc htd hRd hbd
    obtain ⟨as, hals, hos, htas, hoffs, rfl⟩ := hI.va_loc hts hRs hbs
    obtain ⟨ws, hread⟩ := hI.read_some hbs hals hos htas hoffs
    obtain ⟨hl, hrel⟩ := hI.read_rel hbs hals hos htas hoffs hread
    obtain ⟨hl', hall⟩ := readBytes_spec hread
    obtain ⟨f', hw⟩ := hI.va_write hbd hald hod htad hoffd hl
    let mc := m.commit qs true
    have hbc : mc.blocks bd = some dblk := by simpa [mc] using hbd
    have hlec : MemExt ta ta m mc := MemExt.ofBlocks (by simp [mc])
    have hIc : MemInv ta mc f := hI.commit qs true
    have hlb : (Mem.getBytes sblk os C.vaListSize).length = C.vaListSize := by simp [Mem.getBytes]
    obtain ⟨hI', hext, hk⟩ := hIc.vaSet (q := qd) hbc hald hod htad (bs := Mem.getBytes sblk os C.vaListSize)
      (ws := ws) (by rw [hl, hlb]) (by rw [hlb]; exact hoffd)
      (fun i hi => by
        rw [hlb] at hi
        have e : (Mem.getBytes sblk os C.vaListSize)[i]'(by rw [hlb]; exact hi) = sblk.contents (os + i) := by
          simp [Mem.getBytes]
        rw [e]; exact hlec.byteRel (hrel i hi))
      true (writeBytes_eq hw)
    have hRs' := hR.touches hbs hals hos rfl htas hoffs
    have hVs' := hV.touches hbs hals hos htas hoffs hnvs
    have hRd' := hR.touches hbd hald hod rfl htad hoffd
    have hVd' := hV.touches hbd hald hod htad hoffd hnvd
    have hWd' := hW.touchesW hbd hald hod hwr htad hoffd
    obtain ⟨a', hta', -, -, hbndd⟩ := hI.placed bd dblk hbd
    rw [htad] at hta'; cases hta'
    obtain ⟨a'', hta'', -, -, hbnds⟩ := hI.placed bs sblk hbs
    rw [htas] at hta''; cases hta''
    have h64d : ad + od + 24 ≤ 2 ^ 64 := by
      unfold Mem.addrBound at hbndd; simp only [C.vaListSize] at hoffd; omega
    have h64s : as + os + 24 ≤ 2 ^ 64 := by
      unfold Mem.addrBound at hbnds; simp only [C.vaListSize] at hoffs; omega
    refine ⟨ρ, _, a.temps, f', ?_, .vaCopy hpd hps hRs hbs hRd hbd hwr hnvs hnvd,
      hI', hlec.trans hext, (Keeps.ofBlocks (by simp [mc])).trans hk, hρ.ext (hlec.trans hext)⟩
    have hl24 : ws.length = 24 := hl
    simp only [C.vaListSize] at hRs' hVs' hRd' hVd' hWd' hread
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxd, hxs, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hltd, ofNat_toNat hlts, h64d, h64s, and_self, ↓reduceIte, Cfg.loadBytes, Cfg.storeBytes,
      C.vaListSize, touches_or, hRs', hVs', hRd', hVd', hWd', hl24, Bool.or_false, Bool.false_eq_true, hread, hw]
    rfl

/-! ### Volatile accesses (volatile part (c)) -/

/-- A volatile event's value only reveals. -/
theorem volVal_grow {m m' : Mem} {t : Sty} {v : Val} {x : BitVec t.width} (h : VolVal m t v m' x) : Grow m m' := by
  cases h with
  | ptr _ hR _ => exact revealPtr_grow hR
  | _ => exact Grow.refl _

/-- **The value of a volatile event**: for a value related to the flat
word `x`, the source can give the event the bits `x` (`IR.VolVal`):
those of an integer, of a floating value, or of a live pointer's address
(for `&a[1]` with `a` at `0x1000`, `0x1004`), the source revealing the
pointer's block (at `0x1000`, its base); any bits for a value `C.VolAbi`
gives none. -/
theorem MemInv.volVal_exists' (hI : MemInv ta m f) {t : Sty} {v : Val} {x : BitVec t.width}
    (hv : ValRel ta m t.width v x) : ∃ m', VolVal m t v m' x ∧ MemInv ta m' f ∧ Grow m m' := by
  by_cases hd : VolDef m t v
  · cases t with
    | int w s =>
      cases v <;> simp only [VolDef] at hd
      rename_i n
      have e : x = BitVec.ofInt w.n n := hv
      subst e
      exact ⟨m, .int, hI, Grow.refl m⟩
    | ptr =>
      cases v <;> simp only [VolDef] at hd
      rename_i p
      obtain ⟨t₀, ht, e⟩ := hv
      subst e
      obtain ⟨m', hR, hI', hg, ha⟩ := hI.revealPtr_exists ht.norm hd
      exact ⟨m', .ptr hd hR ha, hI', hg⟩
    | flt fm =>
      cases fm <;> cases v <;> simp only [VolDef] at hd
      · rename_i b
        have e : x = BitVec.ofNat 32 b.toNat := hv
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
        subst e
        exact ⟨m, .f32, hI, Grow.refl m⟩
      · rename_i b
        have e : x = BitVec.ofNat 64 b.toNat := hv
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
        subst e
        exact ⟨m, .f64, hI, Grow.refl m⟩
  · exact ⟨m, .indet hd, hI, Grow.refl m⟩

/-- `volVal_exists'`, of a typed relation. -/
theorem MemInv.volVal_exists (hI : MemInv ta m f) {t : Sty} {v : Val} {x : BitVec t.width}
    (hv : TRel ta m t v x) : ∃ m', VolVal m t v m' x ∧ MemInv ta m' f ∧ Grow m m' :=
  hI.volVal_exists' hv.1

/-- **Volatile accesses.** Whenever the source can make a volatile access,
the flat machine makes it (`Cfg.FAct.vinstr`), and the source can make it
with the flat machine's event and a related result: the access as
`instr_sim`'s `load` or `store`, the block revealed at its target
address, and the event's bits the flat value's (`MemInv.volVal_exists`). -/
theorem vol_instr_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R W : Nat → Bool}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hW : Avoids ta m W wSel)
    {i : Instr} {ev₁ : Event} {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : VolInstrStep X ρ i m ev₁ ρ₁ m₁) :
    ∃ ev ρ' m' temps f', a.vinstr FL R W f i = some (ev, temps, f') ∧
      VolInstrStep X ρ i m ev ρ' m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' ∧ TempsRel ta m' ρ' temps := by
  have evr := fun {t : Sty} (e : Expr t) {v : Val} (h : e.eval X ρ = some v) => eval_rel hsym hslot hρ e h
  cases hs with
  | @load t x p al ch _ q b off m₁ v base m₂ m₃ bits hke hp hL _ _ =>
    obtain ⟨xa, hxa, hra⟩ := evr p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ : ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧
        blk.isObject = true ∧ ta b = some a ∧ off + (Cfg.chunkOf t).size ≤ blk.size ∧ tt = a + off := by
      cases ch
      · exact hI.load_loc htt hL
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
      · cases t with
        | ptr =>
          obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL)
          exact hI.load_loc (c := .fnPtr) htt hL₁
        | int w s => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.int w s)) _ _ _ _ _ _ from hL)
        | flt fm => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
    obtain ⟨ws, hread, m'', v', hL', hI', hext, hk, hv⟩ := hI.loadAt htt hL
    have htouch := hR.touches hb hal ho rfl hta hoff
    obtain ⟨blk', hb', -, -, hal', -⟩ := hk.kept b blk hb
    obtain ⟨a₁, m₂', hta₁, hRv, hI₂, hg₂, -⟩ := hI'.reveal_exists hb' (by rw [hal']; exact hal)
    rw [hta] at hta₁; cases hta₁
    obtain ⟨m₃', hVV, hI₃, hg₃⟩ := hI₂.volVal_exists (hv.ext (hg₂.memExt ta))
    have hg := (hg₂.trans hg₃).memExt ta
    refine ⟨_, _, m₃', a.temps.set x (ofBytes t.width ws), f, ?_, .load hke hp hL' hRv hVV, hI₃, hext.trans hg,
      hk.trans (Keeps.ofGrow (hg₂.trans hg₃)), (hρ.ext (hext.trans hg)).set x (hv.ext hg)⟩
    simp only [Cfg.FAct.vinstr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, ← chunk_size, htouch, Bool.false_eq_true, ↓reduceIte, hread]
    rfl
  | @store t p e al _ q v b off m₁ base m₂ m₃ bits hp he hS _ _ =>
    obtain ⟨xa, hxa, hra⟩ := evr p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := evr e he
    obtain ⟨blk, a₀, hb, hal, ho, hwr, hta, hoff, rfl, hk⟩ := hI.store_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.store_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hW' := hW.touchesW hb hal ho hwr hta hoff
    obtain ⟨blk', hb', -, -, hal', -⟩ := hk.kept b blk hb
    obtain ⟨a₁, m₂', hta₁, hRv, hI₂, hg₂, -⟩ := hI'.reveal_exists hb' (by rw [hal']; exact hal)
    rw [hta] at hta₁; cases hta₁
    obtain ⟨m₃', hVV, hI₃, hg₃⟩ := hI₂.volVal_exists (hrv.ext (hext.trans (hg₂.memExt ta)))
    have hg := (hg₂.trans hg₃).memExt ta
    refine ⟨_, ρ, m₃', a.temps, f', ?_, .store hp he hS hRv hVV, hI₃, hext.trans hg,
      hk.trans (Keeps.ofGrow (hg₂.trans hg₃)), hρ.ext (hext.trans hg)⟩
    simp only [Cfg.FAct.vinstr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, hR', hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl

/-! ### Atomic accesses that hit a volatile bit (docs/design/ATOMICS.md, A5-1c-iii)

The block rule judges an atomic access by the raw volatile bits of its
object (`IR.NoVolHit`), the flat machine by the layout's volatile bytes
(`FAct.atomHit`); `VolAt` and `VolCover` make the two agree for every
live object the access reaches (`instr_atomHit`, `atomVol_atomHit`), and
a hit makes the same event on both sides (`avol_instr_sim`). -/

/-- Where a load's bytes are: a live object at its target address. -/
theorem MemInv.loadAt_loc (hI : MemInv ta m f) {t : Sty} {ch : LoadKind} {al : Nat} {q : Ptr} {tt : Nat}
    {b : BlockId} {off : Nat} {m₁ : Mem} {v : Val} (htt : PtrTgt ta m q tt)
    (hL : LoadAt ch m (Cfg.chunkOf t) al q b off m₁ v) :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧
      blk.isObject = true ∧ ta b = some a ∧ off + (Cfg.chunkOf t).size ≤ blk.size ∧ tt = a + off := by
  cases ch
  · exact hI.load_loc htt hL
  · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
    exact hI.load_loc htt hL₁
  · cases t with
    | ptr =>
      obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL)
      exact hI.load_loc (c := .fnPtr) htt hL₁
    | int w s => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.int w s)) _ _ _ _ _ _ from hL)
    | flt fm => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)
  · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
    exact hI.load_loc htt hL₁

/-- **An ordinary step of an atomic access is no flat hit**: an
instruction the block rule runs as `InstrStep` (an atomic one asks
`NoVolHit`) touches no volatile byte (`Cfg.volAllB`, the static objects'
and the live frames', by `VolAt`), so `FAct.atomHit` is `false`; every other instruction has none. -/
theorem instr_atomHit {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) {stk : List Cfg.FFrame} (hV : VolAt ta m (Cfg.volAllB FL a stk))
    {i : Instr} {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : InstrStep X ρ i m ρ₁ m₁) : a.atomHit FL stk i = false := by
  have ev := fun {t : Sty} (e : Expr t) {v : Val} (h : e.eval X ρ = some v) => eval_rel hsym hslot hρ e h
  cases hs with
  | @aload t x p al o ch _ q b off m' v hp hL hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.loadAt_loc htt hL
    have hvt := hV.touches hb hal ho hta hoff hnv
    simp only [Cfg.FAct.atomHit, Cfg.FAct.eval, hxa, ofNat_toNat hlt, ← chunk_size, hvt]
  | @astore t p e al o _ q v b off m' hp he hS hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, -, hta, hoff, rfl, -⟩ := hI.store_loc htt hS
    have hvt := hV.touches hb hal ho hta hoff hnv
    simp only [Cfg.FAct.atomHit, Cfg.FAct.eval, hxa, ofNat_toNat hlt, ← chunk_size, hvt]
  | @armw t op x p e al o ch _ q y b off m₁ v z m₂ hp he hL hA hS hnv =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.loadAt_loc htt hL
    have hvt := hV.touches hb hal ho hta hoff hnv
    simp only [Cfg.FAct.atomHit, Cfg.FAct.eval, hxa, ofNat_toNat hlt, ← chunk_size, hvt]
  | _ => rfl

/-- **A hit is a flat hit**: an atomic access the block rule runs as a
hit (`IR.AtomVolInstrStep`, `¬ NoVolHit` of its object) touches a
volatile byte (`Cfg.volAllB`, by `VolCover`), so `FAct.atomHit` is `true`. -/
theorem atomVol_atomHit {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) {stk : List Cfg.FFrame} (hC : VolCover ta m (Cfg.volAllB FL a stk))
    {i : Instr} {ev₁ : Event} {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : AtomVolInstrStep X ρ i m ev₁ ρ₁ m₁) :
    a.atomHit FL stk i = true := by
  have ev := fun {t : Sty} (e : Expr t) {v : Val} (h : e.eval X ρ = some v) => eval_rel hsym hslot hρ e h
  cases hs with
  | @load t x p al o ch _ q b off m₁ v base m₂ m₃ bits hp hL hnv _ _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.loadAt_loc htt hL
    have hvt := hC.touches hb hal ho hta hnv
    simp only [Cfg.FAct.atomHit, Cfg.FAct.eval, hxa, ofNat_toNat hlt, ← chunk_size, hvt]
  | @store t p e al o _ q v b off m₁ base m₂ m₃ bits hp he hS hnv _ _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, -, hta, hoff, rfl, -⟩ := hI.store_loc htt hS
    have hvt := hC.touches hb hal ho hta hnv
    simp only [Cfg.FAct.atomHit, Cfg.FAct.eval, hxa, ofNat_toNat hlt, ← chunk_size, hvt]
  | @rmw t op x p e al o ch _ q y b off m₁ v z m₂ _ _ _ _ _ _ hp he hL hA hS hnv _ _ _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.loadAt_loc htt hL
    have hvt := hC.touches hb hal ho hta hnv
    simp only [Cfg.FAct.atomHit, Cfg.FAct.eval, hxa, ofNat_toNat hlt, ← chunk_size, hvt]

/-- **Atomic accesses that hit a volatile bit.** Whenever the source can
make one (`IR.AtomVolInstrStep`), the flat machine makes it
(`Cfg.FAct.avinstr`), and the source can make it with the flat machine's
event and a related result: the access as `instr_sim`'s, the block
revealed at its target address and the event's bits the flat values'
(`MemInv.volVal_exists`), as `vol_instr_sim`; for a read-modify-write,
the old word's and the new word's (`armw_value`), revealed after the
store. -/
theorem avol_instr_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R W : Nat → Bool}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hW : Avoids ta m W wSel)
    {i : Instr} {ev₁ : Event} {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : AtomVolInstrStep X ρ i m ev₁ ρ₁ m₁) :
    ∃ ev ρ' m' temps f', a.avinstr FL R W f i = some (ev, temps, f') ∧
      AtomVolInstrStep X ρ i m ev ρ' m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' ∧
        TempsRel ta m' ρ' temps := by
  have ev := fun {t : Sty} (e : Expr t) {v : Val} (h : e.eval X ρ = some v) => eval_rel hsym hslot hρ e h
  cases hs with
  | @load t x p al o ch _ q b off m₁ v base m₂ m₃ bits hp hL hnv _ _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.loadAt_loc htt hL
    obtain ⟨ws, hread, m'', v', hL', hI', hext, hk, hv⟩ := hI.loadAt htt hL
    have htouch := hR.touches hb hal ho rfl hta hoff
    obtain ⟨blk', hb', -, -, hal', -⟩ := hk.kept b blk hb
    obtain ⟨a₁, m₂', hta₁, hRv, hI₂, hg₂, -⟩ := hI'.reveal_exists hb' (by rw [hal']; exact hal)
    rw [hta] at hta₁; cases hta₁
    obtain ⟨m₃', hVV, hI₃, hg₃⟩ := hI₂.volVal_exists (hv.ext (hg₂.memExt ta))
    have hg := (hg₂.trans hg₃).memExt ta
    refine ⟨_, _, m₃', a.temps.set x (ofBytes t.width ws), f, ?_, .load hp hL' hnv hRv hVV, hI₃, hext.trans hg,
      hk.trans (Keeps.ofGrow (hg₂.trans hg₃)), (hρ.ext (hext.trans hg)).set x (hv.ext hg)⟩
    simp only [Cfg.FAct.avinstr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, ← chunk_size, htouch, Bool.false_eq_true, ↓reduceIte, hread]
    rfl
  | @store t p e al o _ q v b off m₁ base m₂ m₃ bits hp he hS hnv _ _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hwr, hta, hoff, rfl, hk⟩ := hI.store_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.store_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hW' := hW.touchesW hb hal ho hwr hta hoff
    obtain ⟨blk', hb', -, -, hal', -⟩ := hk.kept b blk hb
    obtain ⟨a₁, m₂', hta₁, hRv, hI₂, hg₂, -⟩ := hI'.reveal_exists hb' (by rw [hal']; exact hal)
    rw [hta] at hta₁; cases hta₁
    obtain ⟨m₃', hVV, hI₃, hg₃⟩ := hI₂.volVal_exists (hrv.ext (hext.trans (hg₂.memExt ta)))
    have hg := (hg₂.trans hg₃).memExt ta
    refine ⟨_, ρ, m₃', a.temps, f', ?_, .store hp he hS hnv hRv hVV, hI₃, hext.trans hg,
      hk.trans (Keeps.ofGrow (hg₂.trans hg₃)), hρ.ext (hext.trans hg)⟩
    simp only [Cfg.FAct.avinstr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, hR', hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl
  | @rmw t op x p e al o ch _ q y b off m₁ v z m₂ _ _ _ _ _ _ hp he hL hA hS hnv _ _ _ =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ : ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧
        blk.isObject = true ∧ ta b = some a ∧ off + (Cfg.chunkOf t).size ≤ blk.size ∧ tt = a + off := by
      cases ch
      · exact hI.load_loc htt hL
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
      · cases t with
        | ptr =>
          obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL)
          exact hI.load_loc (c := .fnPtr) htt hL₁
        | int w s => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.int w s)) _ _ _ _ _ _ from hL)
        | flt fm => exact hI.load_loc htt (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)
      · obtain ⟨m₁, v₁, hL₁⟩ := Mem.LoadV.toLoad hL
        exact hI.load_loc htt hL₁
    obtain ⟨ws, hread, m₁', v', hL', hI₁, hext₁, hk₁, hv'⟩ := hI.loadAt htt hL
    -- The old value is an integer again where the source's is
    -- (`loadAt_int_again`, picks included).
    have hint : ∀ a, v = .int a → ∃ a', v' = .int a' := by
      intro a hva
      subst hva
      cases t with
      | int w s =>
        have hLi : LoadAt ch m (.int w.bytes s) al q b off m₁ (.int a) := hL
        have hLi' : LoadAt ch m (.int w.bytes s) al q b off m₁' v' := hL'
        refine loadAt_int_again (ta := ta) hLi hLi' fun blk' hb' p' j hp' => ?_
        rw [hb] at hb'; cases hb'
        have hIc : MemInv ta (m.commit q true) f := hI.commit q true
        have hoff' : off + (Chunk.int w.bytes s).size ≤ blk.size := hoff
        have hread' : readBytes f (a₀ + off) (Chunk.int w.bytes s).size = some ws := hread
        obtain ⟨hl, hrel⟩ := hIc.read_rel (by simpa using hb) hal ho hta hoff' hread'
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hp'
        have hlen : (Mem.getBytes blk off (Chunk.int w.bytes s).size).length = (Chunk.int w.bytes s).size := by
          simp [Mem.getBytes]
        have := hrel i (by omega)
        have hgi' : blk.contents (off + i) = .frag p' j := by
          rw [← hgi]; simp [Mem.getBytes]
        rw [hgi'] at this
        obtain ⟨-, t', ht', -⟩ := this
        exact ⟨t', ht'⟩
      | ptr =>
        cases ch
        · exact (load_ptr_not_int hL).elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases h)
            (fun h => fun e => load_ptr_not_int (e ▸ h)) (show Mem.LoadV m (Cfg.chunkOf .ptr) _ _ _ _ _ _ from hL) rfl).elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases h)
            (fun h => fun e => by rcases load_fn_val h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [e] at h' <;> cases h')
            (show Mem.LoadV m .fnPtr _ _ _ _ _ _ from hL) rfl).elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases h)
            (fun h => fun e => load_ptr_not_int (e ▸ h)) (show Mem.LoadV m (Cfg.chunkOf .ptr) _ _ _ _ _ _ from hL) rfl).elim
      | flt fm =>
        have hP : ∀ {m₀ m₀' : Mem} {v₀ : Val}, m₀.Load (Cfg.chunkOf (.flt fm)) al q b off m₀' v₀ → v₀ ≠ .int a :=
          fun h => (load_flt_val h).1 a
        cases ch
        · exact (load_flt_val hL).1 a rfl |>.elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases fm <;> cases h) hP hL rfl).elim
        · exact (load_flt_val (show Mem.Load m (Cfg.chunkOf (.flt fm)) _ _ _ _ _ _ from hL)).1 a rfl |>.elim
        · exact (loadV_val_of_load (P := fun v => v ≠ .int a) (by intro s h; cases fm <;> cases h) hP hL rfl).elim
    obtain ⟨z', hA', hz'⟩ := armw_value hA hint hv' (hrv.ext hext₁)
    have htt₁ : PtrTgt ta m₁' q (a₀ + off) := hext₁.ptrTgt htt
    -- The store, in the memory the flat-matching load leaves.
    have henc : ∃ bs, Mem.encode (Cfg.chunkOf t) z' = some bs := by
      cases op
      case xchg =>
        cases hA; cases hA'
        cases hS with | mk _ _ _ he => exact ⟨_, he⟩
      all_goals
        cases t with
        | int w s =>
          cases v' <;> simp [ARmwOp.apply] at hA'
          cases y <;> simp at hA'
          subst hA'; exact ⟨_, rfl⟩
        | _ => cases v' <;> cases y <;> simp [ARmwOp.apply] at hA'
    obtain ⟨bs, henc⟩ := henc
    obtain ⟨m₂', hS'⟩ := store_after_loadAt (chunk_size_pos t) rfl hL hS hL' hI₁.bounded henc
    obtain ⟨blk', a₀', hb', hal', ho', hwr', hta', hoff', hat', hk₂⟩ := hI₁.store_loc htt₁ hS'
    obtain ⟨f', hw, hI₂, hext₂⟩ := hI₁.store_n (chunk_ne_bool t) (width_eq t) htt₁ hz' hS'
    have htouch := hR.touches hb hal ho rfl hta hoff
    have hW' := (hW.keeps hk₁ (fun _ _ => rfl)).touchesW hb' hal' ho' hwr' hta' hoff'
    rw [← hat'] at hW'
    -- The block revealed after the store, then the two words' bits.
    obtain ⟨blk'', hb'', -, -, hal'', -⟩ := hk₂.kept b blk' hb'
    obtain ⟨a₁, m₃', hta₁, hRv, hI₃, hg₃, -⟩ := hI₂.reveal_exists hb'' (by rw [hal'']; exact hal')
    rw [hta] at hta₁; cases hta₁
    have he₃ := hext₂.trans (hg₃.memExt ta)
    obtain ⟨m₄', hV₁, hI₄, hg₄⟩ := hI₃.volVal_exists (hv'.ext he₃)
    have he₄ := he₃.trans (hg₄.memExt ta)
    obtain ⟨m₅', hV₂, hI₅, hg₅⟩ := hI₄.volVal_exists' (he₄.valRel hz')
    have he₅ := he₄.trans (hg₅.memExt ta)
    refine ⟨_, _, m₅', a.temps.set x (ofBytes t.width ws), f', ?_, .rmw hp he hL' hA' hS' hnv hRv hV₁ hV₂, hI₅,
      hext₁.trans he₅, hk₁.trans (hk₂.trans (Keeps.ofGrow ((hg₃.trans hg₄).trans hg₅))),
      (hρ.ext (hext₁.trans he₅)).set x (hv'.ext he₅)⟩
    simp only [Cfg.FAct.avinstr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, Cfg.storeBytes, length_bytesOf, ← chunk_size, htouch, hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hread, hw]
    rfl

end VerifiedCC.Bridge
