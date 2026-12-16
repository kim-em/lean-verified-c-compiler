/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Expr
import VerifiedCC.IR.Cfg.Flat

/-!
# The memory bridge: instructions

`instr_sim`: whenever the source (`IR.InstrStep`, the instruction rules
`Cfg.lts` runs on) can execute an instruction other than a call, the
flat machine (`FAct.instr`) executes it too, and the source can make a
step whose temporaries and memory are related to the flat ones, with the
blocks' shapes unchanged (`Keeps`), provided no live object meets the
bytes the flat machine reserves and no writable object meets the bytes
it treats as read-only (`Avoids`).

A pointer-to-integer conversion is defined only if every address the
conversion may give is representable (`InstrStep.ptrToInt`), so the flat
placement's address is too.

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {m : Mem} {f : FMem}

/-! ### Bytes no live object meets -/

/-- Whether objects of kind `k` are writable (`Block.isWritable`). -/
def kindWritable : BlockKind → Bool
  | .object w => w
  | .function _ _ => false

theorem isWritable_eq (blk : Block) : blk.isWritable = kindWritable blk.kind := by
  unfold Block.isWritable kindWritable; rfl

/-- No live object of a kind `sel` selects meets a byte of `R`. -/
def Avoids (ta : TA) (m : Mem) (R : Nat → Bool) (sel : BlockKind → Bool) : Prop :=
  ∀ b blk a i, m.blocks b = some blk → blk.alive = true → blk.isObject = true → sel blk.kind = true →
    ta b = some a → i < blk.size → R (a + i) = false

theorem Avoids.touches {R : Nat → Bool} {sel : BlockKind → Bool} (h : Avoids ta m R sel) {b : BlockId}
    {blk : Block} {a off n : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (ho : blk.isObject = true) (hs : sel blk.kind = true) (hta : ta b = some a) (hoff : off + n ≤ blk.size) :
    Flat.touches R (a + off) n = false := by
  simp only [Flat.touches, List.any_eq_false, List.mem_range]
  intro i hi
  rw [Nat.add_assoc, h b blk a (off + i) hb hal ho hs hta (by omega)]
  simp

theorem Avoids.keeps {ta' : TA} {m' : Mem} {R : Nat → Bool} {sel : BlockKind → Bool} (h : Avoids ta m R sel)
    (hk : Keeps m m') (hta : ∀ b, (m.blocks b).isSome → ta' b = ta b) : Avoids ta' m' R sel := by
  intro b blk' a i hb' hal ho hs hta' hi
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, e4, -, -⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    have ho' : blk.isObject = true := by unfold Block.isObject at ho ⊢; rw [← e4]; exact ho
    rw [hta b (by simp [hb])] at hta'
    exact h b blk a i hb (e3 ▸ hal) ho' (e4 ▸ hs) hta' (e1 ▸ hi)

/-! ### Widths and chunks -/

theorem chunk_size (t : Sty) : (Cfg.chunkOf t).size = t.width / 8 := by
  cases t with
  | int w s => cases w <;> rfl
  | ptr => rfl

theorem width_eq (t : Sty) : t.width = 8 * (Cfg.chunkOf t).size := by
  cases t with
  | int w s => cases w <;> rfl
  | ptr => rfl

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

/-- The source never loads a floating value at a temporary's type. -/
theorem load_noFlt {t : Sty} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : Mem.Load m (Cfg.chunkOf t) al p b off m' v) : NoFlt v := by
  cases h with
  | mk _ _ hD =>
    cases t <;> simp only [Cfg.chunkOf] at hD
    all_goals (cases hD <;> first | trivial | (split <;> trivial))

theorem valRel_cast {n n' : Nat} (h : n = n') {v : Val} {ws : List (BitVec 8)}
    (hv : ValRel ta m n v (ofBytes n ws)) : ValRel ta m n' v (ofBytes n' ws) := by subst h; exact hv

theorem ofBytes_cast {n n' : Nat} (h : n = n') {ws : List (BitVec 8)} {i : Int}
    (hv : ofBytes n ws = BitVec.ofInt n i) : ofBytes n' ws = BitVec.ofInt n' i := by subst h; exact hv

/-- A loaded value and the flat word read. -/
theorem load_trel {t : Sty} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    {ws : List (BitVec 8)} (hL : Mem.Load m (Cfg.chunkOf t) al p b off m' v)
    (hv : ValRel ta m' (8 * (Cfg.chunkOf t).size) v (ofBytes (8 * (Cfg.chunkOf t).size) ws)) :
    TRel ta m' t v (ofBytes t.width ws) := by
  cases t with
  | ptr => exact ⟨hv, (fun i e => by subst e; exact (load_ptr_not_int hL).elim), fun _ _ => rfl, load_noFlt hL⟩
  | int w s =>
    have hf : ∀ i, v = .int i → Sty.IntFits w s i := fun i e => by subst e; exact load_int_fits hL
    have e8 := width_eq (.int w s)
    refine ⟨valRel_cast e8.symm hv, fun i e => ?_, (fun q e => by subst e; exact (load_int_not_ptr hL).elim),
      load_noFlt hL⟩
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

theorem MemInv.store_loc (hI : MemInv ta m f) {c : Chunk} {al : Nat} {p : Ptr} {t : Nat} {v : Val} {b : BlockId}
    {off : Nat} {m' : Mem} (hp : PtrTgt ta m p t) (hS : Mem.Store m c al p v b off m') :
    ∃ blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.isWritable = true ∧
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
      · exact ⟨t₁, t₂, hp, hq, rfl⟩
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

/-! ### Instructions -/

/-- **Instructions.** Whenever the source can execute an instruction
other than a call, the flat machine executes it, and the source can make
a related step. -/
theorem instr_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R W : Nat → Bool}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hW : Avoids ta m W kindWritable)
    (hWs : ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → W (x + i) = false)
    {i : Instr} {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : InstrStep X ρ i m ρ₁ m₁) :
    ∃ ρ' m' temps f', a.instr FL R W f i = some (temps, f') ∧
      InstrStep X ρ i m ρ' m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' ∧ TempsRel ta m' ρ' temps := by
  have ev := fun {t : Sty} (e : Expr t) {v : Val} (h : e.eval X ρ = some v) => eval_rel hsym hslot hρ e h
  cases hs with
  | @set t x e v _ he =>
    obtain ⟨xv, hx, hr⟩ := ev e he
    exact ⟨_, m, a.temps.set x xv, f, by simp [Cfg.FAct.instr, Cfg.FAct.eval, hx], .set he, hI,
      MemExt.refl _ _, Keeps.refl _, hρ.set x hr⟩
  | @load t x p al _ q b off m' v hp hL =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl⟩ := hI.load_loc htt hL
    obtain ⟨ws, hread, m'', v', hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool t) htt hL
    have htouch := hR.touches hb hal ho rfl hta hoff
    refine ⟨_, m'', a.temps.set x (ofBytes t.width ws), f, ?_, .load hp hL', hI', hext, hk,
      (hρ.ext hext).set x (load_trel hL' hv)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
      Cfg.loadBytes, ← chunk_size, htouch, Bool.false_eq_true, ↓reduceIte, hread]
    rfl
  | @store t p e al _ q v b off m' hp he hS =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hwr, hta, hoff, rfl, hk⟩ := hI.store_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.store_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hW' := hW.touches hb hal ho (by rw [← isWritable_eq]; exact hwr) hta hoff
    refine ⟨ρ, _, a.temps, f', ?_, .store hp he hS, hI', hext, hk, hρ.ext hext⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, hR', hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl
  | @init t p e al _ q v b off m' s hp he hS hsl =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    have hlt := hI.lt_of_ptrTgt htt
    obtain ⟨xv, hxv, hrv⟩ := ev e he
    obtain ⟨blk, a₀, hb, hal, ho, hta, hoff, rfl, hk⟩ := hI.init_loc htt hS
    obtain ⟨f', hw, hI', hext⟩ := hI.init_n (chunk_ne_bool t) (width_eq t) htt hrv.1 hS
    have hR' := hR.touches hb hal ho rfl hta hoff
    have hW' : Flat.touches W (a₀ + off) (Cfg.chunkOf t).size = false := by
      simp only [Flat.touches, List.any_eq_false, List.mem_range]
      intro i hi
      rw [Nat.add_assoc, hWs s b blk a₀ hsl hb hal hta (off + i) (by omega)]
      simp
    refine ⟨ρ, _, a.temps, f', ?_, .init hp he hS hsl, hI', hext, hk, hρ.ext hext⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, hxv, Option.bind_eq_bind, Option.bind_some,
      ofNat_toNat hlt, Cfg.storeBytes, length_bytesOf, ← chunk_size, hR', hW', Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw]
    rfl
  | @ptrAdd x p k _ q n q' scale hp hk hA =>
    obtain ⟨xa, hxa, hra⟩ := ev p hp
    obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
    obtain ⟨xk, hxk, hrk⟩ := ev k hk
    have hxk' : xk = BitVec.ofInt 64 n := hrk.1
    obtain ⟨t', ht', he⟩ := hI.ptrAdd_tgt htt.norm hA
    have hm : (m.commitAdd q (n * scale)).blocks = m.blocks := by simp
    refine ⟨_, _, a.temps.set x (BitVec.ofNat 64 t'), f, ?_, .ptrAdd hp hk hA, hI.commitAdd _ _,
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
      | f32 _ => exact hra.2.2.2.elim
      | f64 _ => exact hra.2.2.2.elim
      | undef => simp [truth] at ht
      | mixed => simp [truth] at ht
      | void => simp [truth] at ht
    refine ⟨_, m, a.temps.set x (boolBits b), f, ?_, .ptrTruth hp ht, hI, MemExt.refl _ _,
      Keeps.refl _, hρ.set x (trel_bool b)⟩
    simp only [Cfg.FAct.instr, Cfg.FAct.eval, hxa, Option.bind_eq_bind, Option.bind_some, key]
    rfl

end VerifiedCC.Bridge
