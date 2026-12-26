/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Combined
import VerifiedCC.Proof.Lower.VolSim

/-!
# The atomic operations of the lowered code, against C's

docs/design/ATOMICS.md, PR A5-1: each atomic instruction the lowering
emits (`LowRAt.aload`, `astore`, `axchg`, `armwOld`, `armwNew`, `afence`)
is matched by C's `AtomicStep` with the same result and memory, or C's
operation is undefined (`AtomNoStep`, the premises of `C.Step.atomicUB`
beyond the redex's shape, or for a read-modify-write after a pick
`C.AtomicUBSome.pickedRMW`, `C.Step.atomicUBSome`). These are the instruction-level facts, which
use no typing; the facts a typing gives (the conversions of a
read-modify-write, `IntConv`, and its computation type) are premises,
which A5-2's `Typed` rule supplies to A5-3 and A5-4:

* `atomAcc_spec`: the access `Lower.atomAcc` admits is C's lock-free
  access of a non-volatile object, at the lowered type's chunk
  (`ChunkR`), read as `readKind` gives;
* `load_achunk`: the lowered read (`LoadAt`) is C's `Mem.LoadV`, picking
  as C picks, but for a `_Bool` byte above 1, which C does not read (C17
  6.2.6.1p5);
* `armw_apply`: the locked operation, at the object's width, is C's
  integer operation in a computation type at least as wide (`armwOf`; the
  lowering checks the width), converted back;
* `aload_sim`, `astore_sim`, `axchg_sim`, `armw_rmw_sim`, `afence_sim`,
  `asfence_sim`:
  the operations; `armwNew_sets`: the new value of an operate-then-fetch,
  recomputed after the read-modify-write.

`atomic_signal_fence` is `asfence` (`LowRAt.asfence`), which does
nothing, as C's `AtomicStep.signalFence` (`asfence_sim`); selection
drops it.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

theorem ofInt_setWidth_le {N M : Nat} (h : N ≤ M) (a : Int) :
    (BitVec.ofInt M a).setWidth N = BitVec.ofInt N a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hM : (0 : Int) < (2 ^ M : Nat) := by exact_mod_cast Nat.two_pow_pos M
  have hN : (0 : Int) < (2 ^ N : Nat) := by exact_mod_cast Nat.two_pow_pos N
  have h1 : 0 ≤ a % ((2 ^ M : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ a % ((2 ^ N : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hd : ((2 ^ N : Nat) : Int) ∣ ((2 ^ M : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 h
  apply Int.ofNat.inj
  change (((a % ((2 ^ M : Nat) : Int)).toNat % 2 ^ N : Nat) : Int) = ((a % ((2 ^ N : Nat) : Int)).toNat : Int)
  rw [Int.natCast_emod, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.emod_emod_of_dvd _ hd]

theorem ofInt_toNat_le {N M : Nat} (r : BitVec M) : BitVec.ofInt N (r.toNat : Int) = r.setWidth N := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem ofInt_toInt_le {N M : Nat} (h : N ≤ M) (r : BitVec M) : BitVec.ofInt N r.toInt = r.setWidth N := by
  rw [← ofInt_setWidth_le h, BitVec.ofInt_toInt]

theorem convTo_ofInt (w : Bits) (s : Bool) (v : Int) :
    convTo w s v = if s then (BitVec.ofInt w.n v).toInt else ((BitVec.ofInt w.n v).toNat : Int) := by
  unfold convTo C.wrapS C.wrapU
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
    have : (0 : Int) < (2 ^ w.n : Nat) := by exact_mod_cast Nat.two_pow_pos w.n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    norm_cast
  · rfl

theorem ofInt_convTo (w : Bits) (s : Bool) (v : Int) : BitVec.ofInt w.n (convTo w s v) = BitVec.ofInt w.n v := by
  rw [convTo_ofInt]; cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ofInt_toNat_le, BitVec.setWidth_eq]
  · simp only [↓reduceIte, BitVec.ofInt_toInt]

theorem convTo_congr {w : Bits} {s : Bool} {a b : Int} (h : BitVec.ofInt w.n a = BitVec.ofInt w.n b) :
    convTo w s a = convTo w s b := by
  rw [convTo_ofInt, convTo_ofInt, h]

theorem ofInt_wrapU {N M : Nat} (h : N ≤ M) (v : Int) : BitVec.ofInt N (C.wrapU M v) = BitVec.ofInt N v := by
  rw [← ofInt_setWidth_le h, ← ofInt_setWidth_le h (a := v)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, C.wrapU]
  norm_cast
  rw [Int.emod_emod]

theorem ofInt_sub' {n : Nat} (x y : Int) : BitVec.ofInt n (x - y) = BitVec.ofInt n x - BitVec.ofInt n y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- **The locked operation is C's, at the object's width**: where C's
integer operation in a computation type at least as wide as the object's
(`hN`) gives `z` from the old value converted (`a`, with the old value's
bits `x`) and the operand `b`, the locked operation on the old value and
the operand converted to the object's type gives `z` converted back. -/
theorem armw_apply {op : ArithOp} {rop : ARmwOp} {w : Bits} {s sc : Bool} {M : Nat} {x a b z : Int}
    (hop : armwOf op = some rop) (hN : w.n ≤ M) (ha : BitVec.ofInt w.n a = BitVec.ofInt w.n x)
    (hz : C.intArith op sc M a b = some z) :
    rop.apply (.int w s) (.int x) (.int (convTo w s b)) = some (.int (convTo w s z)) := by
  have hbit : ∀ (f : ∀ {n}, BitVec n → BitVec n → BitVec n),
      (∀ {n k} (p q : BitVec n), (f p q).setWidth k = f (p.setWidth k) (q.setWidth k)) →
      BitVec.ofInt w.n (if sc then (f (BitVec.ofInt M a) (BitVec.ofInt M b)).toInt
        else ((f (BitVec.ofInt M a) (BitVec.ofInt M b)).toNat : Int)) =
      BitVec.ofInt w.n ((f (BitVec.ofInt w.n x) (BitVec.ofInt w.n (convTo w s b))).toNat : Int) := by
    intro f hf
    rw [ofInt_toNat_le, BitVec.setWidth_eq, ofInt_convTo, ← ha]
    have : BitVec.ofInt w.n (if sc then (f (BitVec.ofInt M a) (BitVec.ofInt M b)).toInt
        else ((f (BitVec.ofInt M a) (BitVec.ofInt M b)).toNat : Int)) =
        (f (BitVec.ofInt M a) (BitVec.ofInt M b)).setWidth w.n := by
      cases sc
      · exact ofInt_toNat_le _
      · exact ofInt_toInt_le hN _
    rw [this, hf, ofInt_setWidth_le hN, ofInt_setWidth_le hN]
  cases op <;> simp only [armwOf, reduceCtorEq, Option.some.injEq] at hop <;> subst hop <;>
    simp only [ARmwOp.apply, C.intArith, Option.some.injEq, C.Val.int.injEq] at hz ⊢
  · -- `+`
    apply convTo_congr
    rw [BitVec.ofInt_add, ofInt_convTo, ← ha, ← BitVec.ofInt_add]
    cases sc
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz; subst hz; rw [ofInt_wrapU hN]
    · simp only [↓reduceIte, C.checkS] at hz; split at hz
      · cases hz; rfl
      · cases hz
  · -- `-`
    apply convTo_congr
    rw [ofInt_sub', ofInt_convTo, ← ha, ← ofInt_sub']
    cases sc
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hz; subst hz; rw [ofInt_wrapU hN]
    · simp only [↓reduceIte, C.checkS] at hz; split at hz
      · cases hz; rfl
      · cases hz
  · subst hz; exact convTo_congr (hbit (· &&& ·) fun _ _ => BitVec.setWidth_and).symm
  · subst hz; exact convTo_congr (hbit (· ^^^ ·) fun _ _ => BitVec.setWidth_xor).symm
  · subst hz; exact convTo_congr (hbit (· ||| ·) fun _ _ => BitVec.setWidth_or).symm

/-! ### The object's chunk -/

theorem chunkOf_atomic {T : Target} {es : Array EnumInfo} {b : CType} {sz al : Nat} {c : C.Chunk} {t : Sty}
    (hc : C.chunkOf T es (.atomic b sz al) = some c) (hs : styOf? es T b = some t) : C.chunkOf T es b = some c := by
  cases b with
  | int k =>
    cases k <;> simp only [C.chunkOf] at hc ⊢ <;> (try split at hc) <;> (try simp_all) <;> simp [styOf?] at hs
  | pointer q =>
    obtain ⟨qt, qq, qw⟩ := q
    cases qt <;> simp only [C.chunkOf] at hc ⊢ <;> split at hc <;> simp_all
  | _ => first | (simp [C.chunkOf] at hc; done) | simp [styOf?] at hs

/-- The lowered type of a scalar type with a C chunk: the chunk is the
lowered type's (`ChunkR`), for an atomic type its base's. -/
theorem chunk_sty {T : Target} {es : Array EnumInfo} {τ : CType} {fl : Bool} {c : C.Chunk} {t : Sty}
    (hc : C.chunkOf T es τ = some c) (hs : styOf? es T τ.nonAtomic fl = some t) (ht : ∀ f, t ≠ .flt f) : ChunkR c t := by
  have hs' := styOf?_scalar_fl hs ht
  have hb : C.chunkOf T es τ.nonAtomic = some c := by
    cases τ with
    | atomic b sz al => exact chunkOf_atomic hc hs'
    | _ => exact hc
  clear hc hs
  generalize τ.nonAtomic = τ at hb hs'
  cases τ with
  | int k =>
    by_cases hk : k = .bool
    · subst hk
      simp only [C.chunkOf, Option.some.injEq] at hb; subst hb
      unfold styOf? at hs'; dsimp only at hs'; split at hs' <;> simp at hs'
      subst hs'; exact .inr (.inl ⟨rfl, rfl⟩)
    · cases t with
      | int w s =>
        have hbits := styOf_notBits hs'
        have hc' : C.chunkOf T es (.int k) = some (.int (T.intLayout k).size (T.isSigned k)) := by
          cases k <;> first | exact absurd rfl hk | rfl | simp [IntKind.isBits] at hbits
        rw [hc'] at hb; cases hb
        obtain ⟨-, -, hs⟩ := styOf_int hs' hk
        left; simp only [Cfg.chunkOf, styOf_bytes hs' hk, hs]
      | ptr => cases k <;> simp [styOf?, bitsOf] at hs' <;> (try split at hs') <;> simp_all
      | flt f => exact absurd rfl (ht f)
  | pointer q =>
    simp only [styOf?, Option.some.injEq] at hs'; subst hs'
    obtain ⟨qt, qq, qw⟩ := q
    cases qt <;> simp only [C.chunkOf, Option.some.injEq] at hb <;> subst hb <;>
      first | exact .inl rfl | exact .inr (.inr ⟨rfl, rfl⟩)
  | enum e =>
    -- An enumerated type of the slice (E3-i): its compatible integer
    -- type's chunk and lowered type.
    cases he : Frontend.Slice.enumSliceKind? es e with
    | none => simp [styOf?, he] at hs'
    | some k =>
      have hkb := Frontend.Slice.enumSliceKind?_ne_bool he
      rw [styOf?_enum_int he] at hs'
      simp only [C.chunkOf, Frontend.Slice.enumSliceKind?_enumKind he] at hb
      split at hb
      · cases hb
        cases t with
        | int w s =>
          obtain ⟨-, -, hs⟩ := styOf_int hs' hkb
          left; simp only [Cfg.chunkOf, styOf_bytes hs' hkb, hs]
        | ptr => cases k <;> simp [styOf?, bitsOf] at hs' <;> (try split at hs') <;> simp_all
        | flt f => exact absurd rfl (ht f)
      · cases hb
  | _ => simp [styOf?] at hs'

theorem chunkOf_of_atomicAccessOf {T : Target} {es : Array EnumInfo} {q : QualType} {c : C.Chunk} {al : Nat}
    (h : C.atomicAccessOf T es q = some (c, al)) : C.accessOf T es q = some (c, al) ∧ C.chunkOf T es q.ty = some c := by
  have hac : C.accessOf T es q = some (c, al) := by
    unfold C.atomicAccessOf at h; split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  refine ⟨hac, ?_⟩
  unfold C.accessOf at hac; split at hac
  · cases hac; assumption
  · cases hac

/-- **The access `atomAcc` admits**: through a non-volatile-qualified lvalue, at
C's lock-free chunk and alignment, the lowered type's chunk (`ChunkR`),
read as an ordinary read through the object's lvalue is (`readKind`). -/
theorem atomAcc_spec {T : Target} {es : Array EnumInfo} {q : QualType} {fl : Bool} {t : Sty} {al : Nat} {lk : LoadKind}
    (h : atomAcc T es q fl = some (t, al, lk)) :
    q.quals.volatile = false ∧ styOf? es T q.ty.nonAtomic fl = some t ∧ (t = .ptr ∨ ∃ w s, t = .int w s) ∧
      ∃ c, C.atomicAccessOf T es q = some (c, al) ∧ C.accessOf T es q = some (c, al) ∧ ChunkR c t ∧
        lk = readKind T es q := by
  unfold atomAcc at h
  split at h
  · cases h
  rename_i hv
  split at h
  · rename_i c al' w s hacc hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hac, hc⟩ := chunkOf_of_atomicAccessOf hacc
    exact ⟨by simpa using hv, hs, .inr ⟨w, s, rfl⟩, c, hacc, hac, chunk_sty hc hs (by simp), rfl⟩
  · rename_i c al' hacc hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hac, hc⟩ := chunkOf_of_atomicAccessOf hacc
    exact ⟨by simpa using hv, hs, .inl rfl, c, hacc, hac, chunk_sty hc hs (by simp), rfl⟩
  · cases h

/-! ### The read of the object -/

section
open VerifiedCC.Proof.CStep

/-- **The atomic read is C's**: the lowered read (`LoadAt` of `readKind`
at the IR type's chunk) is C's `Mem.LoadV` at the object's chunk, but for
a `_Bool` whose byte is neither 0 nor 1, which C does not read (C17
6.2.6.1p5): with the addresses the lowered read revealed fixed in
advance (`load_placed`), C's read has no result. A `_Bool`'s chunk does
not pick, so it is read `plain`, as its byte (`.int 1 false`), and C's
read of it is `Mem.Load` (`LoadV.ofNonPick`); a pointer to a function is
read at `Chunk.fnPtr` (`fnChunk`), any other at its chunk, picking as C
picks. -/
theorem load_achunk {T : Target} {es : Array EnumInfo} {qt : QualType} {m m₁ : C.Mem} {c : C.Chunk} {t : Sty}
    {al al' : Nat} {q : C.Ptr} {b : C.BlockId} {off : Nat} {v : C.Val}
    (hac : C.accessOf T es qt = some (c, al')) (hcr : ChunkR c t)
    (hw : C.MInv m) (hpos : ObjPos m) (h : LoadAt (readKind T es qt) m (Cfg.chunkOf t) al q b off m₁ v) :
    m.LoadV c al q b off m₁ v ∨
      (c = .bool ∧ C.Mem.RevealMore m (fillAddr m m₁) ∧
        ∀ b' off' m₁' x', ¬ (fillAddr m m₁).LoadV c al q b' off' m₁' x') := by
  rcases hcr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (loadAt_readKind hac h)
  · have hk : readKind T es qt = .plain := by simp [readKind, hac, C.Chunk.picks, C.Chunk.wide]
    rw [hk] at h
    have hL : m.Load (.int 1 false) al q b off m₁ v := h
    cases hL with
    | mk hres hb hd =>
      cases hd with
      | int he hi =>
        obtain ⟨y, rfl⟩ := intBytes_single hi
        by_cases hle : y.toNat ≤ 1
        · have hd' := C.Mem.Decode.bool he hi hle
          rw [← intOfBytes_byte] at hd'
          exact .inl (.ofNonPick (.mk hres hb hd') rfl)
        · obtain ⟨hmore, hdet⟩ := load_placed hw hpos h
          refine .inr ⟨rfl, hmore, fun b' off' m₁' x' hl₂ => ?_⟩
          replace hl₂ := hl₂.load_of_nonPick rfl
          obtain ⟨-, -, -, rfl⟩ := hdet _ _ _ _ (load_bool_int hl₂)
          rcases load_bool_val hl₂ with h₀ | ⟨z, hz, hz'⟩
          · cases h₀
          · rw [intOfBytes_byte] at hz
            have : y.toNat = z.toNat := by exact_mod_cast C.Val.int.inj hz
            omega
      | indet h₁ h₂ he hi => exact .inl (.ofNonPick (.mk hres hb (.indet (by simp) (by simp) he hi)) rfl)
  · have hk : readKind T es qt = .fnPtr := by simp [readKind, hac]
    rw [hk] at h
    exact .inl h

end

/-! ### The operations -/

/-- C's atomic operation `r` is undefined from `m` (`C.Step.atomicUB`,
given the redex's shape): once more addresses are revealed, it has no
step. -/
def AtomNoStep (L : C.Linked) (a : C.Act) (r : C.RExpr) (m : C.Mem) : Prop :=
  ∃ m₁, C.Mem.RevealMore m m₁ ∧ ¬ ∃ acc r' m', C.AtomicStep ⟨L, a⟩ r m₁ acc r' m'

theorem chunkOf_bool_inv {T : Target} {es : Array EnumInfo} {τ : CType} (h : C.chunkOf T es τ = some .bool) :
    τ.nonAtomic = .int .bool := by
  cases τ with
  | int k => cases k <;> simp [C.chunkOf, CType.nonAtomic] at h ⊢
  | pointer q => obtain ⟨qt, qq, qw⟩ := q; cases qt <;> simp [C.chunkOf] at h
  | atomic b sz al =>
    cases b with
    | int k => cases k <;> simp only [C.chunkOf] at h <;> split at h <;> simp_all [CType.nonAtomic]
    | pointer q => obtain ⟨qt, qq, qw⟩ := q; cases qt <;> simp only [C.chunkOf] at h <;> split at h <;> simp_all
    | float k => simp only [C.chunkOf] at h; split at h <;> simp_all [Option.map_eq_some_iff]
    | _ => simp [C.chunkOf] at h
  | float k => simp [C.chunkOf, Option.map_eq_some_iff] at h
  | complex k => simp [C.chunkOf, Option.map_eq_some_iff] at h
  | enum e => simp only [C.chunkOf] at h; split at h <;> (try split at h) <;> simp_all
  | _ => simp [C.chunkOf] at h

section
open VerifiedCC.Proof.CStep
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {fl : Bool} {obj val : Ast.Expr}
  {o : MemOrder} {ty : QualType} {q : C.Ptr} {pa : Expr .ptr} {al : Nat} {lk : LoadKind}

/-- An access the lowered instruction makes with no volatile hit
(`NoVolHit`) hits none in C (`AtomicAcc.VolHit`). -/
theorem not_volHitAt_of {m : C.Mem} {b : C.BlockId} {off n : Nat} (h : NoVolHit m b off n) : ¬ m.VolHitAt b off n :=
  fun ⟨blk, hb, hv⟩ => h blk hb hv

/-- **An atomic load** (`Instr.aload`) is C's `AtomicStep.load`, with the
same value and memory and no volatile hit, or C's load is undefined (a
`_Bool` byte above 1). -/
theorem aload_sim {fp : C.Footprint} {t : Sty} {x : Temp t}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk)) (ho : o.isLoadOrder = true)
    (hw : C.MInv m) (hpos : ObjPos m) (hp : pa.eval G ρ = some (.ptr q))
    (h : InstrStep G ρ (.aload x pa al o lk) m ρ' m') :
    ∃ v, ρ' = ρ.set ⟨_, x⟩ v ∧
      ((∃ acc, C.AtomicStep ⟨L, a⟩ (.op (.atomicLoad obj o false) ty [.loc q fp]) m acc (.val v fp.settleCall) m' ∧
          ¬ acc.VolHit m) ∨
        AtomNoStep L a (.op (.atomicLoad obj o false) ty [.loc q fp]) m) := by
  obtain ⟨-, -, -, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  cases h with
  | aload hp' hl hnv =>
    rw [hp] at hp'; cases hp'
    refine ⟨_, rfl, ?_⟩
    rcases load_achunk hac hcr hw hpos hl with hl' | ⟨rfl, hmore, hno⟩
    · exact .inl ⟨_, .load ho hacc hl', fun hh => not_volHitAt_of hnv (hcr.size ▸ hh)⟩
    · refine .inr ⟨_, hmore, fun ⟨_, _, _, hs⟩ => ?_⟩
      cases hs with
      | load _ hacc' hl₂ => rw [hacc] at hacc'; cases hacc'; exact hno _ _ _ _ hl₂

/-- **An atomic store** (`Instr.astore`) is C's `AtomicStep.store`, with
the same memory and no volatile hit. -/
theorem astore_sim {f₁ f₂ : C.Footprint} {t : Sty} {e : Expr t} {v : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk)) (ho : o.isStoreOrder = true)
    (hnc : C.NoConflict [f₁, f₂]) (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (h : InstrStep G ρ (.astore pa e al o) m ρ' m') :
    ρ' = ρ ∧ ∃ acc, C.AtomicStep ⟨L, a⟩ (.op (.atomicStore obj val o false) ty [.loc q f₁, .val v f₂]) m acc
      (.val (C.storeResult ty.ty v) (f₁ ++ f₂).settleCall) m' ∧ ¬ acc.VolHit m := by
  obtain ⟨-, -, -, c, hacc, -, hcr, -⟩ := atomAcc_spec hA
  cases h with
  | astore hp' he' hst hnv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    exact ⟨rfl, _, .store ho hacc hnc (hcr.store_iff.2 hst), fun hh => not_volHitAt_of hnv (hcr.size ▸ hh)⟩

/-- **An atomic exchange** (`Instr.armw .xchg`) is C's
`AtomicStep.exchange`, with the same old value and memory, or C's
exchange is undefined (a `_Bool` byte above 1). -/
theorem axchg_sim {f₁ f₂ : C.Footprint} {t : Sty} {x : Temp t} {e : Expr t} {v : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (t, al, lk))
    (hnc : C.NoConflict [f₁, f₂]) (hw : C.MInv m) (hpos : ObjPos m) (hp : pa.eval G ρ = some (.ptr q))
    (he : e.eval G ρ = some v) (h : InstrStep G ρ (.armw .xchg x pa e al o lk) m ρ' m') :
    ∃ v₀, ρ' = ρ.set ⟨_, x⟩ v₀ ∧
      ((∃ acc, C.AtomicStep ⟨L, a⟩ (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m acc
        (.val v₀ (f₁ ++ f₂).settleCall) m' ∧ ¬ acc.VolHit m) ∨
        AtomNoStep L a (.op (.atomicExchange obj val o false) ty [.loc q f₁, .val v f₂]) m) := by
  obtain ⟨-, -, -, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  cases h with
  | armw hp' he' hl happ hst hnv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    simp only [ARmwOp.apply, Option.some.injEq] at happ; subst happ
    refine ⟨_, rfl, ?_⟩
    rcases load_achunk hac hcr hw hpos hl with hl' | ⟨rfl, hmore, hno⟩
    · exact .inl ⟨_, .exchange hacc hnc ⟨hl', hcr.store_iff.2 hst⟩, fun hh => not_volHitAt_of hnv (hcr.size ▸ hh)⟩
    · refine .inr ⟨_, hmore, fun ⟨_, _, _, hs⟩ => ?_⟩
      cases hs with
      | exchange hacc' _ har => rw [hacc] at hacc'; cases hacc'; exact hno _ _ _ _ har.1

/-- The types of an atomic integer read-modify-write the lowering admits:
the object's and the computation's integer kinds, the lowered
conversions into them C's (`convInt`), and the object's chunk the
lowered type's. -/
theorem armw_rmw_types {ct : QualType} {w wc : Bits} {s sc : Bool}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (.int w s, al, lk))
    (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hct : styOf? (L.enums a.unit) L.target ct.ty fl = some (.int wc sc)) (hcb : ct.ty ≠ .int .bool) :
    ∃ kA kc, C.intKindIn (L.prog a.unit).enums obj.ty.ty.nonAtomic = some kA ∧
      C.intKindIn (L.prog a.unit).enums ct.ty = some kc ∧ (∀ x, convTo w s x = C.convInt L.target kA x) ∧
      (∀ x, convTo wc sc x = C.convInt L.target kc x) ∧
      C.atomicAccessNV L.target (L.enums a.unit) obj.ty = some (Cfg.chunkOf (.int w s), al) ∧
      C.accessOf L.target (L.enums a.unit) obj.ty = some (Cfg.chunkOf (.int w s), al) ∧
      lk = readKind L.target (L.enums a.unit) obj.ty := by
  obtain ⟨hv, hs, -, c, hacc, hac, hcr, rfl⟩ := atomAcc_spec hA
  have hs₀ := styOf?_scalar_fl hs (by simp)
  have hnb : obj.ty.ty.nonAtomic ≠ .int .bool := by rintro h; rw [h] at hb; exact absurd hb (by decide)
  obtain ⟨kA, hiA, hs', hkAb, -⟩ := styOf_int_inv hs₀
  replace hkAb := hkAb hnb
  have hct₀ := styOf?_scalar_fl hct (by simp)
  obtain ⟨kc, hic, hct', hkcb, -⟩ := styOf_int_inv hct₀
  replace hkcb := hkcb hcb
  have hcc : c = Cfg.chunkOf (.int w s) := by
    rcases hcr with hc | ⟨rfl, -⟩ | ⟨-, h⟩
    · exact hc
    · exact absurd (chunkOf_bool_inv (chunkOf_of_atomicAccessOf hacc).2) hnb
    · cases h
  subst hcc
  exact ⟨kA, kc, by rw [prog_enums₀]; exact hiA, by rw [prog_enums₀]; exact hic, convTo_convInt hs' hkAb,
    convTo_convInt hct' hkcb, by simp [C.atomicAccessNV, hv, hacc], hac, rfl⟩

/-- **An atomic integer read-modify-write, from its parts**: the lowered
read, locked operation and write (`InstrStep.armw`'s premises but
`NoVolHit`, `AtomVolInstrStep.rmw`'s but the event's) are C's
`AtomicStep.rmw` where C's operation is defined, with its access at the
same place and the same old and new values, and the same memory; where
it is undefined, so is C's step (`armw_rmw_sim`). -/
theorem armw_rmw_core {op : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind} {old : Bool}
    {f₁ f₂ : C.Footprint} {w wc : Bits} {s sc : Bool} {rop : ARmwOp} {yb : Int}
    {b : C.BlockId} {off : Nat} {m₁ m₂ : C.Mem} {v z : C.Val}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (.int w s, al, lk)) (hop : armwOf op = some rop)
    (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hct : styOf? (L.enums a.unit) L.target ct.ty fl = some (.int wc sc)) (hcb : ct.ty ≠ .int .bool) (hwc : w.n ≤ wc.n)
    (hk : KindR k (.int wc sc)) (htc : IntConv tc) (hfc : IntConv fc)
    (hnc : C.NoConflict [f₁, f₂]) (hw : C.MInv m) (hpos : ObjPos m)
    (hl : LoadAt lk m (Cfg.chunkOf (.int w s)) al q b off m₁ v)
    (happ : rop.apply (.int w s) v (.int (convTo w s yb)) = some z)
    (hst : m₁.Store (Cfg.chunkOf (.int w s)) al q z b off m₂) :
    ∃ xi, v = .int xi ∧
      (∀ zc, C.intArith op sc wc.n (convTo wc sc xi) yb = some zc → z = .int (convTo w s zc) ∧
        C.AtomicStep ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m
          (.access (C.labelOrder o) b off (Cfg.chunkOf (.int w s)).size (some (.int xi)) (some z))
          (.val (if old then .int xi else z) (f₁ ++ f₂).settleCall) m₂) ∧
      (C.intArith op sc wc.n (convTo wc sc xi) yb = none →
        AtomNoStep L a (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m ∨
        C.AtomicUBSome ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m) := by
  obtain ⟨kA, kc, hiA', hic', hcA, hcc, hNV, hac, rfl⟩ := armw_rmw_types hA hb hct hcb
  replace hl := loadAt_readKind hac hl
  obtain ⟨xi, rfl⟩ : ∃ xi, v = .int xi := by
    cases v <;> first | exact ⟨_, rfl⟩ |
      (cases op <;> simp only [armwOf, reduceCtorEq, Option.some.injEq] at hop <;> subst hop <;>
        simp [ARmwOp.apply] at happ)
  refine ⟨xi, rfl, fun zc hz => ?_, fun hz => ?_⟩
  · have ha : BitVec.ofInt w.n (convTo wc sc xi) = BitVec.ofInt w.n xi := by
      rw [← ofInt_setWidth_le hwc, ofInt_convTo, ofInt_setWidth_le hwc]
    rw [armw_apply hop hwc ha hz] at happ
    cases happ
    have hconv : C.Conv L.target (L.prog a.unit) m₁ tc obj.ty.ty.nonAtomic ct.ty (.int xi) m₁
        (.int (C.convInt L.target kc xi)) := .int htc hiA' hic'
    have hback : C.Conv L.target (L.prog a.unit) m₁ fc ct.ty obj.ty.ty.nonAtomic (.int zc) m₁
        (.int (C.convInt L.target kA zc)) := .int hfc hic' hiA'
    rw [← hcc] at hconv
    rw [← hcA] at hback
    have hnew : C.AtomicRMWNew L.target (L.prog a.unit) obj.ty.ty.nonAtomic (.arith op k ct tc fc false) m₁ (.int xi)
        (.int yb) m₁ (.int (convTo w s zc)) := .arith hconv (kindR_arith hk) hz hback
    exact ⟨rfl, C.AtomicStep.rmw (X := ⟨L, a⟩) (old := old) (o := o) (ty := ty) (val := val) hNV hnc hnew ⟨hl, hst⟩⟩
  · obtain ⟨m₂', hfix, hdet⟩ := loadV_placed hw hpos hl
    have hno : ¬ ∃ acc r' m', C.AtomicStep ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
        [.loc q f₁, .val (.int yb) f₂]) m₂' acc r' m' := by
      rintro ⟨_, _, _, hs₂⟩
      cases hs₂ with
      | rmw hacc' _ hnew har =>
        rw [hNV] at hacc'; cases hacc'
        have hx := (hdet _ _ _ _ har.1).2.2.2
        rw [hx] at hnew
        cases hnew with
        | arith hconv hk' hz' _ =>
          obtain ⟨_, he₁, -, he₂⟩ := conv_intKind_inv htc hiA' hic' hconv
          cases he₁; cases he₂
          rw [kindR_arith hk] at hk'; cases hk'
          rw [hcc] at hz
          rw [hz] at hz'; cases hz'
        | farith hf => cases hk <;> simp [C.arithFltOf] at hf
    rcases hfix with hmore | ⟨m₀, xs, hmore, hpc, hsz, hres, hpk⟩
    · exact .inl ⟨_, hmore, hno⟩
    · exact .inr (.pickedRMW ⟨_, _, m₀, _, _, xs, hNV, by simpa using hpc, hsz, hmore, hres, hpk⟩
        ⟨by simp [hNV], .inl (by simp [kindR_arith hk])⟩ hno)

/-- **An atomic integer read-modify-write** (`Instr.armw` of an integer
operation, `armwOf`) is C's `AtomicStep.rmw` where C's operation is
defined, with the same old value and memory, and C's new value the old
value's computed as the lowered code computes it (`convTo` into the
computation type, `intArith`, `convTo` back); where C's operation is
undefined (a signed overflow), so is C's step: once the addresses the
read revealed are fixed (`AtomNoStep`), or the bytes it picked
(`C.AtomicUBSome.pickedRMW`; `loadV_placed`). The conversions are
integer conversions (`IntConv`) and the computation type no `_Bool`, as
the typing of a compound assignment gives them. -/
theorem armw_rmw_sim {op : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind} {old : Bool}
    {f₁ f₂ : C.Footprint} {w wc : Bits} {s sc : Bool} {rop : ARmwOp} {x : Temp (.int w s)} {e : Expr (.int w s)}
    {yb : Int}
    (hA : atomAcc L.target (L.enums a.unit) obj.ty fl = some (.int w s, al, lk)) (hop : armwOf op = some rop)
    (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hct : styOf? (L.enums a.unit) L.target ct.ty fl = some (.int wc sc)) (hcb : ct.ty ≠ .int .bool) (hwc : w.n ≤ wc.n)
    (hk : KindR k (.int wc sc)) (htc : IntConv tc) (hfc : IntConv fc)
    (hnc : C.NoConflict [f₁, f₂]) (hw : C.MInv m) (hpos : ObjPos m) (hp : pa.eval G ρ = some (.ptr q))
    (he : e.eval G ρ = some (.int (convTo w s yb))) (h : InstrStep G ρ (.armw rop x pa e al o lk) m ρ' m') :
    ∃ xi, ρ' = ρ.set ⟨_, x⟩ (.int xi) ∧
      (∀ zc, C.intArith op sc wc.n (convTo wc sc xi) yb = some zc →
        ∃ acc, C.AtomicStep ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m acc
          (.val (if old then .int xi else .int (convTo w s zc)) (f₁ ++ f₂).settleCall) m' ∧ ¬ acc.VolHit m) ∧
      (C.intArith op sc wc.n (convTo wc sc xi) yb = none →
        AtomNoStep L a (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m ∨
        C.AtomicUBSome ⟨L, a⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val old o) ty
          [.loc q f₁, .val (.int yb) f₂]) m) := by
  cases h with
  | armw hp' he' hl happ hst hnv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    obtain ⟨xi, rfl, hdef, hund⟩ := armw_rmw_core (val := val) (old := old) (ty := ty) (k := k) (tc := tc)
      (fc := fc) (o := o) hA hop hb hct hcb hwc hk htc hfc hnc hw hpos hl happ hst
    refine ⟨xi, rfl, fun zc hz => ?_, hund⟩
    obtain ⟨rfl, hs⟩ := hdef zc hz
    exact ⟨_, hs, not_volHitAt_of hnv⟩

/-- **A fence** (`Instr.afence`) is C's `AtomicStep.fence`. -/
theorem afence_sim (h : InstrStep G ρ (.afence o) m ρ' m') :
    ρ' = ρ ∧ m' = m ∧ ∃ acc, C.AtomicStep ⟨L, a⟩ (.op (.atomicFence o) ty []) m acc (.val .void []) m := by
  cases h with
  | afence => exact ⟨rfl, rfl, _, .fence⟩

/-- **A signal fence** (`Instr.asfence`) is C's `AtomicStep.signalFence`. -/
theorem asfence_sim (h : InstrStep G ρ (.asfence o) m ρ' m') :
    ρ' = ρ ∧ m' = m ∧ ∃ acc, C.AtomicStep ⟨L, a⟩ (.op (.atomicSignalFence o) ty []) m acc (.val .void []) m := by
  cases h with
  | asfence => exact ⟨rfl, rfl, _, .signalFence⟩


/-- **The new value, recomputed** (`LowRAt.armwNew`): from the old value
`xi` the read-modify-write left in `n₂ + 1`, the three `set`s after it
compute C's new value where C's operation is defined (`armw_rmw_sim`):
the old value in the computation type, the operation on the operand
`yb`, and the result in the object's type. -/
theorem armwNew_sets {G : Cfg.Ctx} {ρ₁ : Cfg.Temps} {m : C.Mem} {n₂ : Nat} {w wc wv : Bits} {s sc sv : Bool}
    {op : ArithOp} {ev : Expr (.int wv sv)} {er : Expr (.int wc sc)} {xi yb zc : Int}
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩)
    (hx : (Expr.temp (⟨n₂ + 1⟩ : Temp (.int w s))).eval G ρ₁ = some (.int xi))
    (hy : ev.eval G (ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))) = some (.int yb))
    (hz : C.intArith op sc wc.n (convTo wc sc xi) yb = some zc) :
    InstrStep G ρ₁ (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))) m
        (ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))) m ∧
      InstrStep G (ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))) (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er) m
        ((ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))).set ⟨.int wc sc, ⟨n₂ + 3⟩⟩ (.int zc)) m ∧
      InstrStep G ((ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))).set ⟨.int wc sc, ⟨n₂ + 3⟩⟩ (.int zc))
        (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc))))) m
        (((ρ₁.set ⟨.int wc sc, ⟨n₂ + 2⟩⟩ (.int (convTo wc sc xi))).set ⟨.int wc sc, ⟨n₂ + 3⟩⟩ (.int zc)).set
          ⟨.int w s, ⟨n₂ + 4⟩⟩ (.int (convTo w s zc))) m := by
  refine ⟨.set ?_, .set ?_, .set ?_⟩
  · simp only [Expr.eval] at hx ⊢; simp [hx, IR.asInt]
  · obtain ⟨w', s', h₁, -, h₃⟩ := arithR_eval har eval_temp_set hy
    cases h₁
    rw [h₃, hz]; rfl
  · simp [Expr.eval, Cfg.Temps.set, IR.asInt]

end

end VerifiedCC.Proof.Lower
