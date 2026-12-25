/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteSel
import VerifiedCC.Bridge.Basic

/-!
# A promoted slot's round trip (M3-c-2)

docs/design/OPT.md, section 3.3 (M3). A load of bytes a store of a
determinate value `v` put there, at the store's IR type `t` (an integer
or the pointer type, not a floating one), reads `roundVal t v` and
leaves the memory as it is (`decode_roundTrip`, `load_roundTrip`,
`loadV_roundTrip`): no pick, no exposure, no ambiguity committed. The
premises: the encoding succeeds, the block's bytes at the load's offset
are that encoding, and the load's pointer is not ambiguous (not
`.amb`), which suffices to rule out any commit effect (a candidate's
own `.slot` operand never is ambiguous). The access's validity (bounds, liveness, C17
6.5.3.2p4) is contained in the load witness (`Mem.Load`, `Mem.LoadV`)
each theorem takes, so a caller proving that a replaced load could
execute must establish it separately. At an integer type that value is the
stored integer converted to the type (`convTo`: the bytes keep the
type's width only); at the pointer type, the pointer itself
(`Mem.Decode.ptrWhole`). The load may be a `plain` one (`Mem.Load`) or a
`char` one (`Mem.LoadV`): its bytes are all integers or a whole
pointer's fragments, none `.undef`, so `Mem.LoadV` has no pick
(`loadV_roundTrip`).

So the pass sets the slot's temporary to `roundVal`'s expression at each
write whose value `detE` certifies determinate (`roundExpr`: `conv` at an integer type, the
value at the pointer type), which needs no typing of the temporaries.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.C

/-- The value a load reads back of a store of `v` at IR type `t`, for a
determinate `v` whose encoding succeeds (`decode_roundTrip`'s premises;
of an indeterminate or mixed value it says nothing). -/
def roundVal : Sty → Val → Val
  | .int w s, .int z => .int (convTo w s z)
  | _, v => v

/-- The bytes of a store of a determinate value: an integer at an integer
chunk, a pointer at the pointer chunk. -/
theorem encode_determ {t : Sty} {v : Val} {bs : List AByte} (ht : t.isFlt = false) (hd : Determ v)
    (h : Mem.encode (Cfg.chunkOf t) v = some bs) :
    (∃ w s z, t = .int w s ∧ v = .int z ∧ bs = (bytesOfInt w.bytes z).map .int) ∨
      (∃ p, t = .ptr ∧ v = .ptr p ∧ bs = (List.range 8).map fun i => (.frag p i : AByte)) := by
  rcases hd with ⟨z, rfl⟩ | ⟨p, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · cases t with
    | int w s => simp only [Cfg.chunkOf, Mem.encode, Option.some.injEq] at h; exact .inl ⟨w, s, z, rfl, rfl, h.symm⟩
    | ptr => simp [Cfg.chunkOf, Mem.encode] at h
    | flt f => cases f <;> simp [Cfg.chunkOf, Mem.encode] at h
  · cases t with
    | int w s => simp [Cfg.chunkOf, Mem.encode] at h
    | ptr => simp only [Cfg.chunkOf, Mem.encode, Option.some.injEq] at h; exact .inr ⟨p, rfl, rfl, h.symm⟩
    | flt f => cases f <;> simp [Cfg.chunkOf, Mem.encode] at h
  all_goals cases t with
    | int w s => simp [Cfg.chunkOf, Mem.encode] at h
    | ptr => simp [Cfg.chunkOf, Mem.encode] at h
    | flt f => simp [Sty.isFlt] at ht

theorem exposeFrags_ints {m m' : Mem} : ∀ {xs : List (BitVec 8)}, Mem.ExposeFrags m (xs.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | x :: xs, h => by
    cases h with
    | other _ h => exact exposeFrags_ints h

theorem intBytes_ints (m : Mem) (xs : List (BitVec 8)) : Mem.intBytes m (xs.map .int) = some xs := by
  unfold Mem.intBytes
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, Mem.intByte, ih]; rfl

theorem wholePtr_frags (p : Ptr) : Mem.wholePtr ((List.range 8).map fun i => (.frag p i : AByte)) = some p := by
  simp [Mem.wholePtr, List.range_succ_eq_map]

theorem bytes_n' (w : Bits) : 8 * w.bytes = w.n := by cases w <;> rfl

theorem intOfBytes_bytesOfInt (w : Bits) (s : Bool) (z : Int) :
    intOfBytes s (bytesOfInt w.bytes z) = convTo w s z := by
  have hn := Bridge.natOfBytes_bytesOf (BitVec.ofInt (8 * w.bytes) z) w.bytes rfl
  rw [← Bridge.bytesOfInt_eq] at hn
  have hl : (bytesOfInt w.bytes z).length = w.bytes := by simp [bytesOfInt]
  unfold intOfBytes convTo
  rw [hn, hl, bytes_n']
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt, wrapU]
    have hp : (0 : Int) < 2 ^ w.n := Int.pow_pos (by decide)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast; omega))]
    push_cast; rfl
  · simp only [↓reduceIte, wrapS]
    have : BitVec.ofNat w.n (BitVec.ofInt w.n z).toNat = BitVec.ofInt w.n z :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _))
    rw [this]

/-- **Decoding the bytes of a determinate store.** -/
theorem decode_roundTrip {m m' : Mem} {t : Sty} {v v' : Val} {bs : List AByte} (ht : t.isFlt = false) (hd : Determ v)
    (he : Mem.encode (Cfg.chunkOf t) v = some bs) (h : Mem.Decode m (Cfg.chunkOf t) bs m' v') :
    m' = m ∧ v' = roundVal t v := by
  rcases encode_determ ht hd he with ⟨w, s, z, rfl, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl⟩
  · simp only [Cfg.chunkOf] at h
    cases h with
    | int hx hi =>
      rename_i ints
      have := exposeFrags_ints hx; subst this
      rw [intBytes_ints] at hi; cases hi
      exact ⟨rfl, by simp [roundVal, intOfBytes_bytesOfInt]⟩
    | indet _ _ hx hi =>
      have := exposeFrags_ints hx; subst this
      rw [intBytes_ints] at hi; cases hi
  · simp only [Cfg.chunkOf] at h
    cases h with
    | ptrWhole hw => rw [wholePtr_frags] at hw; cases hw; exact ⟨rfl, rfl⟩
    | ptrInts hw => rw [wholePtr_frags] at hw; cases hw
    | ptrIndet hw => rw [wholePtr_frags] at hw; cases hw
    | indet h1 => exact absurd rfl h1

/-- **A `plain` load of a determinate store's bytes**, through a pointer
that is not ambiguous. -/
theorem load_roundTrip {m m' : Mem} {t : Sty} {v v' : Val} {bs : List AByte} {al : Nat} {q : Ptr} {b off : Nat}
    {blk : C.Block} (ht : t.isFlt = false) (hd : Determ v) (he : Mem.encode (Cfg.chunkOf t) v = some bs) (hq : ∀ b₁ b₂ i s, q ≠ .amb b₁ b₂ i s)
    (hb : m.blocks b = some blk) (hbs : Mem.getBytes blk off (Cfg.chunkOf t).size = bs)
    (h : Mem.Load m (Cfg.chunkOf t) al q b off m' v') : m' = m ∧ v' = roundVal t v := by
  cases h with
  | mk _ hb' hdec =>
    rw [hb] at hb'; cases hb'
    have hc : m.commit q true = m := by
      unfold Mem.commit; split
      · exact absurd rfl (hq _ _ _ _)
      · rfl
    rw [hc, hbs] at hdec
    exact decode_roundTrip ht hd he hdec

theorem encode_noUndef {t : Sty} {v : Val} {bs : List AByte} (ht : t.isFlt = false) (hd : Determ v) (he : Mem.encode (Cfg.chunkOf t) v = some bs) :
    ∀ x ∈ bs, x ≠ .undef := by
  rcases encode_determ ht hd he with ⟨w, s, z, -, -, rfl⟩ | ⟨p, -, -, rfl⟩ <;> simp

/-- **A `char` load of a determinate store's bytes** (`Mem.LoadV`),
through a pointer that is not ambiguous: no pick, as no byte is
`.undef`. -/
theorem loadV_roundTrip {m m' : Mem} {t : Sty} {v v' : Val} {bs : List AByte} {al : Nat} {q : Ptr} {b off : Nat}
    {blk : C.Block} (ht : t.isFlt = false) (hd : Determ v) (he : Mem.encode (Cfg.chunkOf t) v = some bs) (hq : ∀ b₁ b₂ i s, q ≠ .amb b₁ b₂ i s)
    (hb : m.blocks b = some blk) (hbs : Mem.getBytes blk off (Cfg.chunkOf t).size = bs)
    (h : Mem.LoadV m (Cfg.chunkOf t) al q b off m' v') : m' = m ∧ v' = roundVal t v := by
  have hnu := encode_noUndef ht hd he
  have hrv : roundVal t v ≠ .undef := by
    rcases encode_determ ht hd he with ⟨w, s, z, rfl, rfl, -⟩ | ⟨p, rfl, rfl, -⟩ <;> simp [roundVal]
  have hnoU : ∀ i, i < (Cfg.chunkOf t).size → blk.contents (off + i) ≠ AByte.undef := fun i hi => by
    apply hnu
    rw [← hbs]; simp only [Mem.getBytes, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
  generalize hc : Cfg.chunkOf t = c at h hbs
  cases h with
  | char hl =>
    cases hl with
    | load hl _ => rw [← hc] at hl; exact load_roundTrip ht hd he hq hb (hc ▸ hbs) hl
    | regLike hl =>
      rw [← hc] at hl; exact absurd (load_roundTrip ht hd he hq hb (hc ▸ hbs) hl).2.symm hrv
    | undef hl =>
      rw [← hc] at hl; exact absurd (load_roundTrip ht hd he hq hb (hc ▸ hbs) hl).2.symm hrv
    | pick hl =>
      rw [← hc] at hl; exact absurd (load_roundTrip ht hd he hq hb (hc ▸ hbs) hl).2.symm hrv
  | wide _ _ _ hp _ =>
    cases hp with
    | mk hb' _ _ hex =>
      rw [hb] at hb'; cases hb'
      obtain ⟨i, hi, hu⟩ := hex
      exact absurd hu (hnoU i (by rename_i xs _ _ hxs _; rw [hc]; omega))
  | other _ hl _ => rw [← hc] at hl; exact load_roundTrip ht hd he hq hb (hc ▸ hbs) hl

end VerifiedCC.Proof.Opt
