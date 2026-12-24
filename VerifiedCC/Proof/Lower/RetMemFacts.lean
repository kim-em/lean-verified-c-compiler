/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimEnv
import VerifiedCC.Proof.CStep.Snap

/-!
# Facts of the return of a result in memory

The memory facts the simulation of a lowered `return x;` of a
definition whose result is returned in memory (`LowSAt.retMem`,
`MSAt.retMem`) needs, against `C.Step.retOutMem`:

* the store into the result object (`Mem.StoreAgg`) resolves the
  object's pointer for good: an ambiguous pointer has its pick recorded
  (`Mem.commit`), so every later memory that keeps the picks
  (`PickKeep`) normalises it to the object's block (`Pinned`,
  `storeAgg_facts`), whose stored bytes are those the lowered exposure
  reads (`getBytes_setBytes_self`);
* `Lc` shares the closure of the address it returns (`.ptr p`), C that
  of the original returned aggregate value (`.agg bs`), which reaches no
  block. The bytes C stores and exposes (`StoreAgg`, `ExposeFrags`) are
  `bs'`, any bytes `PadStore` allows from `bs`, which may keep a nonzero
  padding byte; the simulation chooses the witness with the padding
  zeroed, which `Lc`'s `copy` stores (C17 6.2.6.1p6 leaves padding
  bytes unspecified). Once the
  conversion of the address has exposed its block (`exp_ptrToInt`), and
  `PickKeep` keeps it exposed, the two closures are the same relation
  (`exposeClosure_ptr_agg`); so are those of `.void` and of no value
  (`exposeClosure_void`), for a return that reached the closing `}`;
* the lowered result type of such a definition is a pointer
  (`ActRAt.sigRet_mem`), whose conversion is C's of the address
  (`toAbiRet_ptr`);
* a returning activation with a result object has no internal caller
  (`InvAt.intRes`, `notInternal_of_res`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

section
open VerifiedCC.C

/-! ### Memories that keep the picks and the exposure -/

/-- `m'` keeps `m`'s picks of ambiguous pointers, every block of `m`,
and each exposed block exposed. -/
structure PickKeep (m m' : Mem) : Prop where
  choice : m'.ambChoice = m.ambChoice
  rep : m'.ambRep = m.ambRep
  blocks : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ (blk.exposed = true → blk'.exposed = true)

theorem PickKeep.refl (m : Mem) : PickKeep m m := ⟨rfl, rfl, fun _ blk h => ⟨blk, h, id⟩⟩

theorem PickKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : PickKeep m₁ m₂) (h₂ : PickKeep m₂ m₃) : PickKeep m₁ m₃ :=
  ⟨h₂.choice.trans h₁.choice, h₂.rep.trans h₁.rep, fun b blk hb => by
    obtain ⟨blk₂, hb₂, he₂⟩ := h₁.blocks b blk hb
    obtain ⟨blk₃, hb₃, he₃⟩ := h₂.blocks b blk₂ hb₂
    exact ⟨blk₃, hb₃, fun h => he₃ (he₂ h)⟩⟩

theorem pk_withExt (m : Mem) (d) : PickKeep m (m.withExt d) := ⟨rfl, rfl, fun _ blk h => ⟨blk, h, id⟩⟩

theorem pk_update {m : Mem} {b : BlockId} {blk' : Block}
    (h : ∀ blk, m.blocks b = some blk → blk.exposed = true → blk'.exposed = true) : PickKeep m (m.update b blk') := by
  refine ⟨rfl, rfl, fun b₀ blk hb => ?_⟩
  by_cases hb₀ : b₀ = b
  · subst hb₀; exact ⟨blk', by rw [update_blocks, if_pos rfl], h blk hb⟩
  · exact ⟨blk, by rw [update_blocks, if_neg hb₀, hb], id⟩

theorem pk_free {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) : PickKeep m (m.free b blk) := by
  have h := pk_update (m := m) (b := b) (blk' := { blk with alive := false, died := some m.clock })
    (fun blk₀ h₀ he => by rw [hb] at h₀; cases h₀; exact he)
  exact ⟨h.choice, h.rep, h.blocks⟩

theorem pk_freeAll : ∀ (bs : List BlockId) (m : Mem), PickKeep m (m.freeAll bs)
  | [], m => PickKeep.refl m
  | b :: bs, m => by
    rw [freeAll]
    split
    · next blk hb => exact (pk_free hb).trans (pk_freeAll bs _)
    · exact pk_freeAll bs m

theorem pk_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : PickKeep m m' := by
  cases h with
  | known => exact PickKeep.refl m
  | fresh h1 => exact pk_update fun blk h he => by rw [h1] at h; cases h; exact he

theorem pk_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : PickKeep m m' := by
  cases h with
  | mk hr _ => exact (pk_reveal hr).trans (pk_update fun _ _ _ => rfl)

theorem pk_share {m m' : Mem} {b : BlockId} {a : Nat} (h : Share m b m' a) : PickKeep m m' := by
  cases h with
  | mk hr _ => exact (pk_reveal hr).trans (pk_update fun _ _ _ => rfl)

theorem pk_ptrToInt {m m' : Mem} {p : Ptr} {v} (h : PtrToInt m p m' v) : PickKeep m m' := by
  cases h with
  | blk _ _ h => exact pk_expose h
  | addr => exact PickKeep.refl m
  | amb h => exact pk_expose h

theorem pk_revealDead {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : PickKeep m m' := by
  cases h with
  | fresh h1 => exact pk_update fun blk h he => by rw [h1] at h; cases h; exact he
  | _ => exact PickKeep.refl m

theorem pk_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : PickKeep m m' := by
  induction h with
  | nil => exact PickKeep.refl _
  | fragLive _ h _ ih => exact (pk_ptrToInt h).trans ih
  | fragDead _ h _ ih => exact (pk_revealDead h).trans ih
  | other _ _ ih => exact ih

/-- `m'` has every block of `m`, alive as it was, of its size. -/
def LiveKeep (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.size = blk.size

theorem LiveKeep.refl (m : Mem) : LiveKeep m m := fun _ blk h => ⟨blk, h, rfl, rfl⟩

theorem LiveKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : LiveKeep m₁ m₂) (h₂ : LiveKeep m₂ m₃) : LiveKeep m₁ m₃ := by
  intro b blk hb
  obtain ⟨blk₂, hb₂, ha₂, hs₂⟩ := h₁ b blk hb
  obtain ⟨blk₃, hb₃, ha₃, hs₃⟩ := h₂ b blk₂ hb₂
  exact ⟨blk₃, hb₃, ha₃.trans ha₂, hs₃.trans hs₂⟩

theorem lk_update {m : Mem} {b : BlockId} {blk' : Block}
    (h : ∀ blk, m.blocks b = some blk → blk'.alive = blk.alive ∧ blk'.size = blk.size) : LiveKeep m (m.update b blk') := by
  intro b₀ blk hb
  by_cases hb₀ : b₀ = b
  · subst hb₀; exact ⟨blk', by rw [update_blocks, if_pos rfl], h blk hb⟩
  · exact ⟨blk, by rw [update_blocks, if_neg hb₀, hb], rfl, rfl⟩

theorem lk_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : LiveKeep m m' := by
  cases h with
  | known => exact LiveKeep.refl m
  | fresh h1 => exact lk_update fun blk h => by rw [h1] at h; cases h; exact ⟨rfl, rfl⟩

theorem lk_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : LiveKeep m m' := by
  cases h with
  | mk hr hb => exact (lk_reveal hr).trans (lk_update fun _ h => by rw [hb] at h; cases h; exact ⟨rfl, rfl⟩)

theorem lk_ptrToInt {m m' : Mem} {p : Ptr} {v} (h : PtrToInt m p m' v) : LiveKeep m m' := by
  cases h with
  | blk _ _ h => exact lk_expose h
  | addr => exact LiveKeep.refl m
  | amb h => exact lk_expose h

theorem lk_revealDead {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : LiveKeep m m' := by
  cases h with
  | fresh h1 => exact lk_update fun blk h => by rw [h1] at h; cases h; exact ⟨rfl, rfl⟩
  | _ => exact LiveKeep.refl m

theorem lk_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : LiveKeep m m' := by
  induction h with
  | nil => exact LiveKeep.refl _
  | fragLive _ h _ ih => exact (lk_ptrToInt h).trans ih
  | fragDead _ h _ ih => exact (lk_revealDead h).trans ih
  | other _ _ ih => exact ih

/-! ### A pointer resolved for good -/

/-- `p` normalises to offset `off` of block `b` in every memory that
keeps the picks of `m` (`Pinned.keep`): a block pointer, or an ambiguous
one whose pick of its second block is recorded. -/
def Pinned (m : Mem) (p : Ptr) (b : BlockId) (off : Nat) : Prop :=
  (∃ s, p = .blk b off s) ∨ (off = 0 ∧ ∃ b₁ i s, p = .amb b₁ b i s ∧ m.choiceOf i = some true)

theorem Pinned.keep {m m' : Mem} {p : Ptr} {b : BlockId} {off : Nat} (h : Pinned m p b off) (hk : PickKeep m m') :
    Pinned m' p b off := by
  rcases h with h | ⟨h0, b₁, i, s, rfl, hc⟩
  · exact .inl h
  · refine .inr ⟨h0, b₁, i, s, rfl, ?_⟩
    unfold choiceOf at hc ⊢; rw [hk.choice, hk.rep]; exact hc

theorem Pinned.norm {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} (h : Pinned m p b off) :
    ∃ s, m.norm p = .blk b off s := by
  rcases h with ⟨s, rfl⟩ | ⟨rfl, b₁, i, s, rfl, hc⟩
  · exact ⟨s, rfl⟩
  · exact ⟨s, by simp [Mem.norm, hc]⟩

/-- A pointer resolved for an access of more than 0 bytes is pinned to
the block and offset it resolves to, once its pick of the second block
is recorded (`Mem.commit`, as `StoreAgg` records it). -/
theorem pinned_commit {m : Mem} {p : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (hn : 0 < n)
    (hr : Resolve m (m.norm p) n al b off) : Pinned (m.commit p true) p b off := by
  have hsz : ∀ b₁ s, ¬ Resolve m (.blk b₁ (m.blockSize b₁) s) n al b off := by
    intro b₁ s h
    cases h with
    | blk h1 _ _ h4 _ => simp only [blockSize, h1] at h4; omega
  cases p with
  | blk b₀ o s => cases hr; exact .inl ⟨s, rfl⟩
  | addr a => cases hr
  | amb b₁ b₂ i s =>
    cases hc : m.choiceOf i with
    | some c =>
      have hcm : m.commit (.amb b₁ b₂ i s) true = m := by simp [commit, hc]
      rw [hcm]
      cases c with
      | false => simp only [Mem.norm, hc] at hr; exact absurd hr (hsz _ _)
      | true => simp only [Mem.norm, hc] at hr; cases hr; exact .inr ⟨rfl, b₁, i, s, rfl, hc⟩
    | none =>
      have hcm : (m.commit (.amb b₁ b₂ i s) true).choiceOf i = some true := by
        simp only [choiceOf] at hc ⊢; simp [commit, choiceOf, hc]
      simp only [Mem.norm, hc] at hr
      split at hr
      · split at hr
        · cases hr; exact .inr ⟨rfl, b₁, i, s, rfl, hcm⟩
        · cases hr; exact .inr ⟨rfl, b₁, i, s, rfl, hcm⟩
      · exact absurd hr (hsz _ _)

/-- An access aligned for `al` is aligned for 1 (as `Lc`'s `copy`
asks). -/
theorem resolve_align1 {m : Mem} {p : Ptr} {n al : Nat} {b : BlockId} {off : Nat}
    (h : Resolve m p n al b off) : Resolve m p n 1 b off := by
  cases h with
  | blk h1 h2 h3 h4 _ => exact .blk h1 h2 h3 h4 fun _ _ => Nat.mod_one _
  | amb h1 h2 h3 h4 _ => exact .amb h1 h2 h3 h4 fun _ _ => Nat.mod_one _

theorem resolve_live {m : Mem} {q : Ptr} {n al : Nat} {b : BlockId} {off : Nat} {blk : Block}
    (h : Resolve m q n al b off) (hb : m.blocks b = some blk) :
    blk.alive = true ∧ blk.isObject = true ∧ off + n ≤ blk.size := by
  cases h with
  | blk h1 h2 h3 h4 _ => rw [h1] at hb; cases hb; exact ⟨h2, h3, h4⟩
  | amb h1 h2 h3 h4 _ => rw [h1] at hb; cases hb; exact ⟨h2, h3, by omega⟩

theorem getBytes_setBytes_self (blk : Block) (off : Nat) (bs : List AByte) :
    getBytes (setBytes blk off bs) off bs.length = bs := by
  apply List.ext_getElem (by simp [getBytes])
  intro i h₁ h₂
  simp only [getBytes, setBytes, List.getElem_map, List.getElem_range]
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  rfl

/-- **The store into the result object**: its pointer is pinned to the
block and offset stored into, a live object holding the stored bytes
there. -/
theorem storeAgg_facts {m m' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : m.StoreAgg n al p bs b off m') (hn : 0 < n) :
    Pinned m' p b off ∧ ∃ blk, m'.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
      off + n ≤ blk.size ∧ getBytes blk off n = bs := by
  cases h with
  | @mk blk hr hb _ hl =>
    refine ⟨(pinned_commit hn hr).keep (pk_update fun blk₀ h₀ he => ?_), setBytes blk off bs,
      by rw [update_blocks, if_pos rfl], ?_⟩
    · rw [commit_blocks, hb] at h₀; cases h₀; exact he
    · obtain ⟨h1, h2, h3⟩ := resolve_live hr hb
      exact ⟨h1, h2, h3, by rw [← hl]; exact getBytes_setBytes_self blk off bs⟩

/-! ### The closures of the returned address and of the returned aggregate value -/

/-- Block `b` is exposed. -/
def Exp (m : Mem) (b : BlockId) : Prop := ∃ blk, m.blocks b = some blk ∧ blk.exposed = true

theorem Exp.keep {m m' : Mem} {b : BlockId} (h : Exp m b) (hk : PickKeep m m') : Exp m' b := by
  obtain ⟨blk, hb, he⟩ := h
  obtain ⟨blk', hb', he'⟩ := hk.blocks b blk hb
  exact ⟨blk', hb', he' he⟩

/-- Converting a pointer into a block to an integer exposes the block. -/
theorem exp_ptrToInt {m m' : Mem} {b : BlockId} {off : Nat} {s v} (h : PtrToInt m (.blk b off s) m' v) : Exp m' b := by
  cases h with
  | blk _ _ he =>
    cases he with
    | mk _ _ => exact ⟨_, by rw [update_blocks, if_pos rfl], rfl⟩

theorem reachable_ptr {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} {bs : List AByte} (hp : Pinned m p b off)
    (he : Exp m b) (b' : BlockId) : Reachable m [.ptr p] b' ↔ Reachable m [.agg bs] b' := by
  obtain ⟨s, hn⟩ := hp.norm
  unfold Reachable
  constructor
  · rintro ⟨hal, h | ⟨v, hv, hr⟩ | h⟩
    · exact ⟨hal, .inl h⟩
    · simp only [List.mem_singleton] at hv; subst hv
      simp only [ValReach, hn, PtrBlock] at hr
      rcases hr with ⟨o, s', he'⟩ | ⟨_, _, _, _, he', _⟩
      · cases he'; exact ⟨hal, .inl he⟩
      · cases he'
    · exact ⟨hal, .inr (.inr h)⟩
  · rintro ⟨hal, h | ⟨v, hv, hr⟩ | h⟩
    · exact ⟨hal, .inl h⟩
    · simp only [List.mem_singleton] at hv; subst hv; simp [ValReach] at hr
    · exact ⟨hal, .inr (.inr h)⟩

theorem reachable_void (m : Mem) (b : BlockId) : Reachable m [.void] b ↔ Reachable m [] b := by
  unfold Reachable; simp [ValReach]

/-- Two lists of roots that reach the same blocks in every memory of a
property that the closure's steps keep have the same closures. -/
theorem exposeClosure_roots {r₁ r₂ : List Val} (P : Mem → Prop) (hP : ∀ {m m'}, P m → PickKeep m m' → P m')
    (hR : ∀ {m}, P m → ∀ b, Reachable m r₁ b ↔ Reachable m r₂ b) {m m' : Mem} (h : ExposeClosure r₁ m m') (hm : P m) :
    ExposeClosure r₂ m m' := by
  revert hm
  induction h with
  | done hd => intro hm; exact .done fun b blk hb hblk => hd b blk ((hR hm b).2 hb) hblk
  | step hs _ ih =>
    intro hm
    cases hs with
    | mk hr hb hsh hsr => exact .step (.mk ((hR hm _).1 hr) hb hsh hsr) (ih (hP hm (pk_share hsr)))

/-- **The closure of the returned address is that of the returned
aggregate value** (any `.agg bs`, which reaches no block), once the
address's block is exposed. -/
theorem exposeClosure_ptr_agg {m m' : Mem} {p : Ptr} {b : BlockId} {off : Nat} {bs : List AByte}
    (hp : Pinned m p b off) (he : Exp m b) : ExposeClosure [.ptr p] m m' ↔ ExposeClosure [.agg bs] m m' :=
  ⟨fun h => exposeClosure_roots (fun m => Pinned m p b off ∧ Exp m b) (fun h hk => ⟨h.1.keep hk, h.2.keep hk⟩)
      (fun h => reachable_ptr h.1 h.2) h ⟨hp, he⟩,
    fun h => exposeClosure_roots (fun m => Pinned m p b off ∧ Exp m b) (fun h hk => ⟨h.1.keep hk, h.2.keep hk⟩)
      (fun h b' => (reachable_ptr h.1 h.2 b').symm) h ⟨hp, he⟩⟩

/-- The closure of no value is that of no root. -/
theorem exposeClosure_void {m m' : Mem} : ExposeClosure [.void] m m' ↔ ExposeClosure [] m m' :=
  ⟨fun h => exposeClosure_roots (fun _ => True) (fun _ _ => trivial) (fun _ b => reachable_void _ b) h trivial,
    fun h => exposeClosure_roots (fun _ => True) (fun _ _ => trivial) (fun _ b => (reachable_void _ b).symm) h trivial⟩

/-! ### The conversion of the address -/

/-- `Lc`'s conversion of a pointer at the pointer result type: C's
`ToAbi.ptr`'s premises. -/
theorem toAbiRet_ptr {m m₁ : Mem} {q : Ptr} {r : Option AbiVal} (h : Cfg.ToAbiRet m (some .ptr) (.ptr q) m₁ r) :
    ∃ a, r = some (.mk 64 a) ∧ m.LivePtr (m.norm q) ∧ m.PtrToInt (m.norm q) m₁ a := by
  cases h with
  | val h => cases h with | ptr h1 h2 => exact ⟨_, rfl, h1, h2⟩

/-- **The returned address, from `Lc` to C**: `Lc`'s conversion of the
pinned address at the pointer result type and its closure are C's
conversion of the address and the closure of the returned aggregate
value. -/
theorem retAbi_c_of_lc {T : LeanCFrontend.Target} {cs es} {t : LeanCFrontend.Ast.QualType} {m m₂ m₃ : Mem} {p : Ptr}
    {b : BlockId} {off : Nat} {bs : List AByte} {sc : List BlockId} {r : Option AbiVal} (hp : Pinned m p b off)
    (h : Cfg.ToAbiRet m (some .ptr) (.ptr p) m₂ r) (hc : ExposeClosure [.ptr p] (m₂.freeAll sc) m₃) :
    ∃ a, r = some (.mk 64 a) ∧ C.ToAbi T cs es m (.pointer t) (.ptr p) m₂ (.mk 64 a) ∧
      ExposeClosure [.agg bs] (m₂.freeAll sc) m₃ := by
  obtain ⟨a, rfl, h1, h2⟩ := toAbiRet_ptr h
  obtain ⟨s, hn⟩ := hp.norm
  have he : Exp m₂ b := by rw [hn] at h2; exact exp_ptrToInt h2
  have hk := pk_freeAll sc m₂
  exact ⟨a, rfl, .ptr h1 h2, (exposeClosure_ptr_agg ((hp.keep (pk_ptrToInt h2)).keep hk) (he.keep hk)).1 hc⟩

/-- **The returned address, from C to `Lc`** (`retAbi_c_of_lc`'s
converse): from C's closure of the returned aggregate value to `Lc`'s
of the address. -/
theorem retAbi_lc_of_c {T : LeanCFrontend.Target} {cs es} {t : LeanCFrontend.Ast.QualType} {m m₂ m₃ : Mem} {p : Ptr}
    {b : BlockId} {off : Nat} {bs : List AByte} {sc : List BlockId} {r : AbiVal} (hp : Pinned m p b off)
    (h : C.ToAbi T cs es m (.pointer t) (.ptr p) m₂ r) (hc : ExposeClosure [.agg bs] (m₂.freeAll sc) m₃) :
    Cfg.ToAbiRet m (some .ptr) (.ptr p) m₂ (some r) ∧ ExposeClosure [.ptr p] (m₂.freeAll sc) m₃ := by
  cases h with
  | ptr h1 h2 =>
    obtain ⟨s, hn⟩ := hp.norm
    have he : Exp m₂ b := by rw [hn] at h2; exact exp_ptrToInt h2
    have hk := pk_freeAll sc m₂
    exact ⟨.val (.ptr h1 h2), (exposeClosure_ptr_agg ((hp.keep (pk_ptrToInt h2)).keep hk) (he.keep hk)).2 hc⟩

/-! ### The return's shape at a full choice of addresses -/

theorem pk_withAddrs (m : Mem) (f : BlockId → Option Nat) : PickKeep m (m.withAddrs f) :=
  ⟨rfl, rfl, fun b blk h => ⟨{ blk with addr := blk.addr <|> f b }, by simp [withAddrs, h], id⟩⟩

/-- Every block of `m` has an address, and none is at or past `next`. -/
def AllAddr (m : Mem) : Prop :=
  (∀ b, m.next ≤ b → m.blocks b = none) ∧ ∀ b blk, m.blocks b = some blk → blk.addr.isSome = true

theorem AllAddr.lt_next {m : Mem} (h : AllAddr m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    b < m.next := by
  apply Nat.lt_of_not_le; intro hle; rw [h.1 b hle] at hb; cases hb

/-- An address for every block (`withAddrs`, at a constant choice). -/
theorem allAddr_withAddrs {m : Mem} (h : ∀ b, m.next ≤ b → m.blocks b = none) :
    AllAddr (m.withAddrs fun _ => some 0) := by
  refine ⟨fun b hb => by simp [withAddrs, h b hb], fun b blk hb => ?_⟩
  simp only [withAddrs, Option.map_eq_some_iff] at hb
  obtain ⟨blk₀, -, rfl⟩ := hb
  cases blk₀.addr <;> rfl

theorem AllAddr.update {m : Mem} (h : AllAddr m) {b : BlockId} {blk : Block} (hb : b < m.next)
    (ha : blk.addr.isSome = true) : AllAddr (m.update b blk) := by
  refine ⟨fun b' hb' => ?_, fun b' blk' hb' => ?_⟩
  · rw [update_next] at hb'
    rw [update_ne _ _ (fun e => by subst e; exact absurd hb' (Nat.not_le.2 hb))]; exact h.1 b' hb'
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hb'; cases hb'; exact ha
    · rw [update_ne _ _ hbb] at hb'; exact h.2 _ _ hb'

theorem AllAddr.freeAll : ∀ (bs : List BlockId) {m : Mem}, AllAddr m → AllAddr (m.freeAll bs)
  | [], _, h => h
  | b :: bs, m, h => by
    unfold Mem.freeAll
    split
    · rename_i blk hb
      exact AllAddr.freeAll bs (m := m.free b blk) (h.update (h.lt_next hb) (h.2 b blk hb))
    · exact AllAddr.freeAll bs h

theorem filter_length_le' {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) → (l.filter q).length ≤ (l.filter p).length
  | [], _ => Nat.le_refl _
  | y :: l, h => by
    have ih := filter_length_le' p q l fun x hx => h x (by simp [hx])
    cases hq : q y <;> cases hp : p y <;> simp [hq, hp]
    · exact ih
    · omega
    · simp [h y (by simp) hq] at hp
    · exact ih

theorem filter_length_lt' {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) → ∀ x₀ ∈ l, p x₀ = true → q x₀ = false →
      (l.filter q).length < (l.filter p).length
  | [], _, _, hx, _, _ => by simp at hx
  | y :: l, h, x₀, hx, hpx, hqx => by
    have hle := filter_length_le' p q l fun x hx => h x (by simp [hx])
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hpx, hqx]; omega
    · have ih := filter_length_lt' p q l (fun x hx => h x (by simp [hx])) x₀ hx hpx hqx
      cases hq : q y <;> cases hp : p y <;> simp [hq, hp]
      · omega
      · omega
      · simp [h y (by simp) hq] at hp
      · omega

/-- The number of unshared blocks below `next`. -/
def unsharedN (m : Mem) : Nat :=
  ((List.range m.next).filter fun b => match m.blocks b with
    | some blk => !blk.shared
    | none => false).length

/-- **The sharing closure exists where every block has an address**:
each reachable unshared block is alive (`Reachable`) and revealed, so
it can be shared (`Share`, by `Reveal.known`), one fewer of the finitely
many unshared blocks below `next`. -/
theorem closure_of_allAddr (roots : List Val) (m : Mem) (h : AllAddr m) : ∃ m', m.ExposeClosure roots m' := by
  by_cases hall : ∀ b blk, Reachable m roots b → m.blocks b = some blk → blk.shared = true
  · exact ⟨m, .done hall⟩
  · have : ∃ b blk, Reachable m roots b ∧ m.blocks b = some blk ∧ blk.shared = false := by
      apply Classical.byContradiction; intro hne
      apply hall; intro b blk hr hb
      cases he : blk.shared
      · exact absurd ⟨b, blk, hr, hb, he⟩ hne
      · rfl
    obtain ⟨b, blk, hr, hb, he⟩ := this
    obtain ⟨blk₀, hb₀, hal⟩ := hr.1
    rw [hb] at hb₀; cases hb₀
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.2 b blk hb)
    have hS : Share m b (m.update b { blk with exposed := true, shared := true }) a := .mk (.known hb hal ha) hb
    have h₂ : AllAddr (m.update b { blk with exposed := true, shared := true }) :=
      h.update (h.lt_next hb) (by show blk.addr.isSome = true; rw [ha]; rfl)
    have hlt : unsharedN (m.update b { blk with exposed := true, shared := true }) < unsharedN m := by
      unfold unsharedN
      simp only [update_next]
      refine filter_length_lt' _ _ _ (fun y _ hy => ?_) b (List.mem_range.2 (h.lt_next hb))
        (by simp [hb, he]) (by simp)
      by_cases hyb : y = b
      · subst hyb; simp at hy
      · rw [update_ne _ _ hyb] at hy; exact hy
    obtain ⟨m', hcl⟩ := closure_of_allAddr roots _ h₂
    exact ⟨m', .step (.mk hr hb he hS) hcl⟩
termination_by unsharedN m
decreasing_by exact hlt

/-- **`Lc`'s return of a pinned live address has its shape at some
choice of addresses** (`Lc.Step.retOutRefused`'s first premises): at
the constant choice every block has an address, so the conversion
reveals the address's block as it is (`Reveal.known`) and the closure
exists (`closure_of_allAddr`). -/
theorem retShape_of_pinned {m : Mem} {p : Ptr} {b : BlockId} {off : Nat} (sc : List BlockId) (hP : Pinned m p b off)
    {blk : Block} (hb : m.blocks b = some blk) (hal : blk.alive = true) (hoff : off ≤ blk.size)
    (hnx : ∀ b, m.next ≤ b → m.blocks b = none) :
    ∃ f m₁ r m₃, Cfg.ToAbiRet (m.withAddrs f) (some .ptr) (.ptr p) m₁ r ∧ (m₁.freeAll sc).ExposeClosure [.ptr p] m₃ := by
  have hA := allAddr_withAddrs hnx
  have hb0 : (m.withAddrs fun _ => some 0).blocks b = some { blk with addr := blk.addr <|> some 0 } := by
    simp [withAddrs, hb]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hA.2 _ _ hb0)
  obtain ⟨s, hn⟩ := (hP.keep (pk_withAddrs m fun _ => some 0)).norm
  have hE : Expose (m.withAddrs fun _ => some 0) b
      ((m.withAddrs fun _ => some 0).update b { blk with addr := blk.addr <|> some 0, exposed := true }) a :=
    .mk (.known hb0 hal ha) hb0
  have hA₁ := hA.update (hA.lt_next hb0) (blk := { blk with addr := blk.addr <|> some 0, exposed := true })
    (by show (blk.addr <|> some 0).isSome = true; rw [show (blk.addr <|> some 0) = some a from ha]; rfl)
  obtain ⟨m₃, hc⟩ := closure_of_allAddr [.ptr p] _ (AllAddr.freeAll sc hA₁)
  exact ⟨_, _, _, m₃, .val (.ptr (by rw [hn]; exact ⟨_, hb0, hal⟩) (by rw [hn]; exact .blk hb0 hoff hE)), hc⟩

end

/-- The lowered result type of a definition whose result is returned in
memory: the pointer to the result object (`Lower.entryType`). -/
theorem funcMem_sigRet {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl : Bool} {fn : Lc.Func}
    (h : Lower.func Target.x86_64_linux P.view f b fl = .ok fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums f.type.ret.ty = true) : fn.sig.ret = some .ptr := by
  rw [func_eq_mem hm] at h
  obtain ⟨-, -, sig, -, -, -, hsig, -, -, hfs, -⟩ := funcMem_inv h
  rw [hfs, sigOf?_ret_of hsig (by unfold entryType; rw [LeanCFrontend.Ast.Program.view_composites, LeanCFrontend.Ast.Program.view_enums, if_pos hm]; split; nofun)]
  unfold entryType; rw [LeanCFrontend.Ast.Program.view_composites, LeanCFrontend.Ast.Program.view_enums, if_pos hm]; split; cases fl <;> rfl

theorem ActRAt.sigRet_mem {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} (hA : ActRAt fl ps us P a a') {p : C.Ptr} (hp : a.resDest = some p) : a'.fn.sig.ret = some .ptr :=
  funcMem_sigRet hA.fn (by rw [hA.res, hp]; rfl)

/-- An activation with no result object runs a lowering that records
no result in memory. -/
theorem ActRAt.resBytes_none {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} (hA : ActRAt fl ps us P a a') (hd : a.resDest = none) : a'.fn.resBytes = none :=
  func_resBytes hA.fn (by rw [hA.res, hd]; rfl)

/-- An activation with a result object runs a lowering that records the
result's size (`Lc.Func.resBytes`). -/
theorem ActRAt.resBytes_mem {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} (hA : ActRAt fl ps us P a a') (hT : (srcL ps).target = Target.x86_64_linux) {p : C.Ptr}
    (hp : a.resDest = some p) {n : Nat}
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n) :
    a'.fn.resBytes = some n := by
  rw [funcMem_resBytes hA.fn (by rw [hA.res, hp]; rfl), ← hn, hT, CStep.comps_of_unit hA.prog, CStep.enums_of_unit hA.prog]

/-- **A returning activation with a result object has no internal
caller** (`InvAt.intRes`): neither stack has an internal frame on top. -/
theorem notInternal_of_res {EM : EMatch} {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
    {v k a stk m stk'} (hinv : InvAt fl vo ps (.ret v k a stk m)) {p : C.Ptr} (hp : a.resDest = some p)
    (hs : StkRAt EM ps us fl stk stk') : ∀ dst K a'' stk₀, stk' ≠ .internal dst K a'' :: stk₀ := by
  rintro dst K a'' stk₀ rfl
  obtain ⟨e, c, k', a₀, stk₁, rfl, -, -⟩ := hs.internal
  have h : a.resDest = none := hinv.intRes.1
  rw [hp] at h; cases h

/-- C's stack of a returning activation with a result object has no
internal frame on top (`InvAt.intRes`). -/
theorem cNotInternal_of_res {fl vo : Bool} {ps : List Program} [Profiles ps] {v k a stk m}
    (hinv : InvAt fl vo ps (.ret v k a stk m)) {p : C.Ptr} (hp : a.resDest = some p) :
    ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk' := by
  rintro e c k' a' stk' rfl
  have h : a.resDest = none := hinv.intRes.1
  rw [hp] at h; cases h

/-- The result object of a returning activation is more than 16 bytes
(`C.objSize_gt16_of_retInMem`, from `SInvAt`'s `RetMemOK`). -/
theorem InvAt.resSize {fl vo : Bool} {ps : List Program} [Profiles ps] {v k a stk m}
    (hinv : InvAt fl vo ps (.ret v k a stk m)) {p : C.Ptr} (hp : a.resDest = some p) {n : Nat}
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n) : 16 < n := by
  rcases hinv.sinv.2 with ⟨-, -, hd⟩ | ⟨-, hrm, -⟩
  · rw [hp] at hd; cases hd
  · exact C.objSize_gt16_of_retInMem hrm hn

/-- `MemEq` is kept by a pick of the second block. -/
theorem memEq_commit {mC mL : C.Mem} (h : MemEq mC mL) (p : C.Ptr) (s : Bool) : MemEq (mC.commit p s) (mL.commit p s) := by
  have he : (mL.commit p s).extCalls = mL.extCalls := by unfold C.Mem.commit; split <;> (try split) <;> rfl
  show (mC.commit p s).withExt (mL.commit p s).extCalls = mL.commit p s
  rw [he, commit_ext, h]

/-- `MemEq` is kept by an update of a block. -/
theorem memEq_upd {mC mL : C.Mem} (h : MemEq mC mL) (b : C.BlockId) (blk : C.Block) :
    MemEq (mC.update b blk) (mL.update b blk) := by
  show (mC.update b blk).withExt mL.extCalls = mL.update b blk
  rw [update_ext, h]

/-- The result object's pointer is pinned in the memory after the store
and in every later one of the windows. -/
theorem retMem_pinned {fl vo : Bool} {ps : List Program} [Profiles ps] {bs k a stk m p n al bs' b off mS mX mL}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p)
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hk : PickKeep mS mX) (hm : MemEq mX mL) :
    Pinned mL p b off ∧ ∃ blk, mS.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
      off + n ≤ blk.size ∧ getBytes blk off n = bs' := by
  obtain ⟨hP, h⟩ := storeAgg_facts hst (by have := hinv.resSize hp hn; omega)
  exact ⟨by rw [← hm]; exact (hP.keep hk).keep (pk_withExt _ _), h⟩

/-- **`Lc`'s return at the last window has its shape at some choice of
addresses** (`retShape_of_pinned`): the address is pinned to the result
object, alive with the stored bytes in range, in a memory with no block
at or past `next` (`MInv`, along the store and the exposure). -/
theorem retMem_lcShape {fl vo : Bool} {ps : List Program} [Profiles ps] {bs k a stk m p n al bs' b off mS mX mL} (sc : List C.BlockId)
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p)
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hst : m.StoreAgg n al p bs' b off mS) (hef : mS.ExposeFrags bs' mX) (hm : MemEq mX mL) :
    ∃ f m₁ r m₃, Cfg.ToAbiRet (mL.withAddrs f) (some .ptr) (.ptr p) m₁ r ∧ (m₁.freeAll sc).ExposeClosure [.ptr p] m₃ := by
  obtain ⟨hP, blk, hb, hal, -, hsz, -⟩ := retMem_pinned hinv hp hn hst (pk_exposeFrags hef) hm
  obtain ⟨blk', hb', ha', hs'⟩ := lk_exposeFrags hef b blk hb
  have hbL : mL.blocks b = some blk' := by rw [← hm]; exact hb'
  have hw : C.MInv mX := ((storeAgg_pres hst).trans (exposeFrags_pres hef) (minv_of_sinv hinv.sinv rfl)).1
  exact retShape_of_pinned sc hP hbL (by rw [ha']; exact hal) (by rw [hs']; omega)
    (fun b' hb'' => by rw [← hm] at hb'' ⊢; exact hw.bounded b' hb'')

/-! ### The moved exposure -/

/-- **The moved exposure, at a pair of memories equal but for
`extCalls`** (Quake Q5 PR C2, #1544's F1): where the address `p` is
pinned to a live object `b` whose `n` bytes at `off` are `bs'`, `Lc`'s
exposure at its return of `p` (`Cfg.RetExpose`) is C's exposure of
`bs'` (`Mem.ExposeFrags`, as `C.Step.retOutMem` asks), both ways. -/
theorem retExpose_core {MS ML : C.Mem} {p : C.Ptr} {b : C.BlockId} {off n : Nat} {blk : C.Block} {bs' : List C.AByte}
    (hm : MemEq MS ML) (hP : Pinned ML p b off) (hb : MS.blocks b = some blk) (hal : blk.alive = true)
    (ho : blk.isObject = true) (hsz : off + n ≤ blk.size) (hg : getBytes blk off n = bs') :
    (∀ {M}, Cfg.RetExpose (some n) ML (.ptr p) M → MS.ExposeFrags bs' (M.withExt MS.extCalls)) ∧
      (∀ {M}, MS.ExposeFrags bs' M → Cfg.RetExpose (some n) ML (.ptr p) (M.withExt ML.extCalls)) := by
  obtain ⟨s, hns⟩ := hP.norm
  have hbL : ML.blocks b = some blk := by rw [← hm.blocks]; exact hb
  refine ⟨fun {M} h => ?_, fun {M} hef => ?_⟩
  · cases h with
    | expose hn' hb' _ _ _ hef =>
      rw [hns] at hn'; cases hn'
      rw [hbL] at hb'; cases hb'
      rw [hg] at hef
      have := hef.ext (d := MS.extCalls)
      rwa [← hm.eq_withExt] at this
  · have := hef.ext (d := ML.extCalls)
    rw [hm] at this
    exact .expose hns hbL hal ho hsz (by rw [hg]; exact this)

/-- **The moved exposure after the copy** (`retExpose_core`): `Lc`'s
exposure at its return of the result object's address is C's exposure
of the stored bytes, both ways. -/
theorem retMem_expose {m mS mL : C.Mem} {p : C.Ptr} {n al : Nat} {bs' : List C.AByte} {b : C.BlockId} {off : Nat}
    (hst : m.StoreAgg n al p bs' b off mS) (hn0 : 0 < n) (hm : MemEq mS mL) :
    (∀ {M}, Cfg.RetExpose (some n) mL (.ptr p) M → mS.ExposeFrags bs' (M.withExt mS.extCalls)) ∧
      (∀ {M}, mS.ExposeFrags bs' M → Cfg.RetExpose (some n) mL (.ptr p) (M.withExt mL.extCalls)) := by
  obtain ⟨hP, blk, hb, h1, h2, h3, hg⟩ := storeAgg_facts hst hn0
  exact retExpose_core hm (by rw [← hm]; exact hP.keep (pk_withExt _ _)) hb h1 h2 h3 hg

/-- `retMem_expose` at any choice of addresses (`Mem.withAddrs`), which
changes no byte. -/
theorem retMem_expose_at {m mS mL : C.Mem} {p : C.Ptr} {n al : Nat} {bs' : List C.AByte} {b : C.BlockId} {off : Nat}
    (f : C.BlockId → Option Nat) (hst : m.StoreAgg n al p bs' b off mS) (hn0 : 0 < n) (hm : MemEq mS mL) :
    (∀ {M}, Cfg.RetExpose (some n) (mL.withAddrs f) (.ptr p) M → (mS.withAddrs f).ExposeFrags bs' (M.withExt mS.extCalls)) ∧
      (∀ {M}, (mS.withAddrs f).ExposeFrags bs' M → Cfg.RetExpose (some n) (mL.withAddrs f) (.ptr p) (M.withExt mL.extCalls)) := by
  obtain ⟨hP, blk, hb, h1, h2, h3, hg⟩ := storeAgg_facts hst hn0
  have hm' : MemEq (mS.withAddrs f) (mL.withAddrs f) := by
    show (mS.withAddrs f).withExt (mL.withAddrs f).extCalls = mL.withAddrs f
    rw [withAddrs_withExt, withAddrs_extCalls, hm]
  have hb' : (mS.withAddrs f).blocks b = some { blk with addr := blk.addr <|> f b } := by simp [withAddrs, hb]
  exact retExpose_core hm' (by rw [← hm']; exact (hP.keep (pk_withAddrs _ f)).keep (pk_withExt _ _)) hb' h1 h2 h3 hg

end VerifiedCC.Proof.Lower
