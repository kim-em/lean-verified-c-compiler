/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.BitField
import VerifiedCC.Proof.Lower.BfSim

/-!
# A bit-field read back after a store

docs/design/BITFIELDS.md, PR BF-4b-i: the lowering follows each store to
a bit-field with a `bfload` of the field (`Lower.bfStoreI`), whose value
is the expression's. That value is C's: the field's bits, read from the
bytes a store of `x` merged (`C.bfMerge`), are `bfWrap bf x`, whatever
the bytes were.

* `bfMerge_field`: the merged bytes' field bits, as a natural number,
  are `x`'s low `width` bits;
* `bfValue_bfMerge`: read as the field (`C.bfValue`), they are
  `C.bfWrap bf x`;
* `bfRead_of_bfWrite`: in memory, a read of the field after
  `Mem.BFWrite` of `x` exposes nothing and gives `.int (bfWrap bf x)`;
* `bfreadback_sim`: the lowering's `bfload` after the `bfstore`
  (`bfstore_sim`) steps, in the memory the write left, to that value
  and leaves the memory as it is.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend.Ast VerifiedCC.C

/-- The bits `[sh, sh + w)` of `u`, as a mask: `u &&& ((2 ^ w - 1) * 2 ^ sh)`
is those bits in place. -/
theorem and_mask (u w sh : Nat) : u &&& ((2 ^ w - 1) * 2 ^ sh) = u / 2 ^ sh % 2 ^ w * 2 ^ sh := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi : sh ≤ i
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow]
    rw [show i - sh + sh = i by omega]
    cases u.testBit i <;> simp
  · simp [hi]

/-- **The field bits of the merged bytes** are `x`'s low `width` bits,
for bytes that hold the field (`bfCoverLen`). -/
theorem bfMerge_field (bf : BitFieldLayout) (olds : List (BitVec 8)) (x : Int)
    (hl : olds.length = bfCoverLen bf) :
    natOfBytes (bfMerge bf olds x) / 2 ^ bfShift bf % 2 ^ bf.width = (BitVec.ofInt bf.width x).toNat := by
  have hcov : bfShift bf + bf.width ≤ 8 * bfCoverLen bf := by
    simp only [bfCoverLen, bfShift]; omega
  unfold bfMerge
  rw [hl]
  generalize hu : natOfBytes olds = u
  generalize hsh : bfShift bf = sh at hcov
  generalize hb : (BitVec.ofInt bf.width x).toNat = b
  have hblt : b < 2 ^ bf.width := by rw [← hb]; exact (BitVec.ofInt bf.width x).isLt
  generalize hL : bfCoverLen bf = L at hcov
  rw [Bridge.bytesOfInt_eq, Bridge.natOfBytes_bytesOf _ _ rfl, BitVec.toNat_ofInt]
  rw [and_mask]
  -- `u` as `q * 2 ^ sh + r`.
  have hpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hle : u / 2 ^ sh % 2 ^ bf.width * 2 ^ sh ≤ u := by
    have h1 := Nat.mod_le (u / 2 ^ sh) (2 ^ bf.width)
    have h2 := Nat.div_mul_le_self u (2 ^ sh)
    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h2
  rw [← Int.natCast_emod, Int.toNat_natCast]
  -- Below `8 * L` bytes' bits, the reduction changes nothing at the field.
  have hmod : ∀ N : Nat, N % 2 ^ (8 * L) / 2 ^ sh % 2 ^ bf.width = N / 2 ^ sh % 2 ^ bf.width := by
    intro N
    rw [show 2 ^ (8 * L) = 2 ^ sh * 2 ^ (8 * L - sh) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  rw [hmod]
  generalize hq : u / 2 ^ sh = q
  have hu' : u = q * 2 ^ sh + u % 2 ^ sh := by rw [← hq, Nat.mul_comm]; exact (Nat.div_add_mod u _).symm
  generalize hr : u % 2 ^ sh = r at hu'
  have hrlt : r < 2 ^ sh := by rw [← hr]; exact Nat.mod_lt _ hpos
  subst hu'
  have hqc : q % 2 ^ bf.width ≤ q := Nat.mod_le _ _
  have e : q * 2 ^ sh + r - q % 2 ^ bf.width * 2 ^ sh + b * 2 ^ sh =
      r + (q - q % 2 ^ bf.width + b) * 2 ^ sh := by
    rw [Nat.add_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right (2 ^ sh) hqc
    omega
  rw [e, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrlt, Nat.zero_add,
    show q - q % 2 ^ bf.width = 2 ^ bf.width * (q / 2 ^ bf.width) by
      have := Nat.div_add_mod q (2 ^ bf.width); omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hblt]

/-- **The read-back** (`Lower.bfStoreI`): the field read from the bytes
a store of `x` merged is `C.bfWrap bf x`, as C's value of the store. -/
theorem bfValue_bfMerge (bf : BitFieldLayout) (olds : List (BitVec 8)) (x : Int)
    (hl : olds.length = bfCoverLen bf) : bfValue bf (bfMerge bf olds x) = bfWrap bf x := by
  unfold bfValue bfWrap
  simp only [bfMerge_field bf olds x hl]
  cases bf.signed
  · simp only [Bool.false_eq_true, ↓reduceIte, wrapU, BitVec.toNat_ofInt]
    have hp : ((2 ^ bf.width : Nat) : Int) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos bf.width)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp)]
    push_cast; rfl
  · simp only [↓reduceIte, wrapS]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Bytes that are all integers expose nothing. -/
theorem exposeFrags_ints {m : Mem} : ∀ (xs : List (BitVec 8)), Mem.ExposeFrags m (xs.map .int) m
  | [] => .nil
  | _ :: xs => .other (fun _ _ => AByte.noConfusion) (exposeFrags_ints xs)

theorem intBytes_ints (m : Mem) (xs : List (BitVec 8)) : m.intBytes (xs.map .int) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Mem.intBytes, List.map_cons, List.mapM_cons, Mem.intByte] at ih ⊢
    rw [ih]; rfl

theorem length_fillIndet : ∀ (os : List (Option (BitVec 8))) (fs : List (BitVec 8)),
    (fillIndet os fs).length = min os.length fs.length
  | [], _ => by simp [fillIndet]
  | _ :: _, [] => by simp [fillIndet]
  | _ :: os, _ :: fs => by simp [fillIndet, length_fillIndet os fs, Nat.add_min_add_right]

/-- **The read-back after a store**, in memory: after `Mem.BFWrite` of
`x`, the field's bytes are integers, so reading it (`Mem.BFRead`)
exposes nothing and gives `.int (bfWrap bf x)`. -/
theorem bfRead_of_bfWrite {m m₁ : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {x : Int}
    (hw : m.BFWrite bf b o x m₁) : m₁.BFRead bf b o m₁ (.int (bfWrap bf x)) := by
  cases hw with
  | mk hb he hb₁ hfill =>
    rename_i blk m' blk₁ fill
    have hlen : (fillIndet ((Mem.bfBytes blk₁ bf o).map m'.intByte) fill).length = bfCoverLen bf := by
      rw [length_fillIndet, List.length_map, hfill]; simp [Mem.bfBytes, Mem.getBytes]
    have hbytes : Mem.bfBytes (Mem.setBytes blk₁ (o + bfCoverOff bf)
        ((bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m'.intByte) fill) x).map .int)) bf o =
        (bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m'.intByte) fill) x).map .int := by
      exact Bridge.getBytes_setBytes_same (n := bfCoverLen bf) _ _
        (by rw [List.length_map, Bridge.length_bfMerge, hlen])
    have key := Mem.BFRead.mk (m := m'.update b (Mem.setBytes blk₁ (o + bfCoverOff bf)
        ((bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m'.intByte) fill) x).map .int))) (bf := bf) (b := b) (o := o)
      (blk := Mem.setBytes blk₁ (o + bfCoverOff bf)
        ((bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m'.intByte) fill) x).map .int))
      (by simp only [Mem.update, ↓reduceIte]) (by rw [hbytes]; exact exposeFrags_ints _)
    rw [hbytes, intBytes_ints] at key
    simpa only [bfVal, bfValue_bfMerge bf _ x hlen] using key

/-- Integer bytes expose nothing, in the only way: `ExposeFrags` of them
leaves the memory as it is. -/
theorem exposeFrags_ints_eq {m m' : Mem} : ∀ {xs : List (BitVec 8)}, Mem.ExposeFrags m (xs.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | _ :: _, h => by
    cases h with
    | other _ h => exact exposeFrags_ints_eq h

/-- **A read of the field after `Mem.BFWrite` of `x` is determined**: it
exposes nothing and gives `.int (bfWrap bf x)` (`bfRead_of_bfWrite`),
and no other read is possible. -/
theorem bfRead_of_bfWrite_eq {m m₁ m' : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {x : Int} {v : Val}
    (hw : m.BFWrite bf b o x m₁) (h : m₁.BFRead bf b o m' v) : m' = m₁ ∧ v = .int (bfWrap bf x) := by
  cases hw with
  | mk hb he hb₁ hfill =>
    rename_i blk m₀ blk₁ fill
    have hlen : (fillIndet ((Mem.bfBytes blk₁ bf o).map m₀.intByte) fill).length = bfCoverLen bf := by
      rw [length_fillIndet, List.length_map, hfill]; simp [Mem.bfBytes, Mem.getBytes]
    have hbytes : Mem.bfBytes (Mem.setBytes blk₁ (o + bfCoverOff bf)
        ((bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m₀.intByte) fill) x).map .int)) bf o =
        (bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m₀.intByte) fill) x).map .int := by
      exact Bridge.getBytes_setBytes_same (n := bfCoverLen bf) _ _
        (by rw [List.length_map, Bridge.length_bfMerge, hlen])
    cases h with
    | mk hb' he' =>
      rename_i blk'
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      rw [hbytes] at he'
      have := exposeFrags_ints_eq he'
      subst this
      refine ⟨rfl, ?_⟩
      rw [hbytes, intBytes_ints]
      simp only [bfVal, bfValue_bfMerge bf _ x hlen]

/-! ### The read-back's `bfload` -/

section
open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- A resolution at alignment 1 survives a change that keeps the blocks'
size, liveness and kind (`Bridge.Keeps`); alignment 1 holds anywhere. -/
theorem resolve_keeps {m m' : Mem} (hk : Bridge.Keeps m m') {p : Ptr} {n : Nat} {b : BlockId} {off : Nat}
    (h : m.Resolve p n 1 b off) : m'.Resolve p n 1 b off := by
  cases h with
  | blk h1 h2 h3 h4 _ =>
    obtain ⟨blk', h1', hs, -, ha, hk', -⟩ := hk.kept _ _ h1
    exact .blk h1' (by rw [ha]; exact h2) (by simpa only [Block.isObject, hk'] using h3) (by rw [hs]; exact h4)
      (fun _ _ => Nat.mod_one _)
  | amb h1 h2 h3 h4 _ =>
    obtain ⟨blk', h1', hs, -, ha, hk', -⟩ := hk.kept _ _ h1
    exact .amb h1' (by rw [ha]; exact h2) (by simpa only [Block.isObject, hk'] using h3) (by rw [hs]; exact h4)
      (fun _ _ => Nat.mod_one _)

/-- `NoVolHit` forward along `Bridge.Keeps` (the type and size kept). -/
theorem noVolHit_keeps {m m' : Mem} (hk : Bridge.Keeps m m') {b : BlockId} {off n : Nat}
    (h : NoVolHit m b off n) : NoVolHit m' b off n := by
  intro blk' hb' hv
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk'', hb'', hs, -⟩ := hk.kept b blk hb
    rw [hb'] at hb''; cases hb''
    exact h blk hb ((Bridge.volBits_congr (hk.ty b blk blk' hb hb') hs).1 hv)

/-- A committed choice stays committed: committing `q` again, in a
memory with the ambiguities of `m.commit q s`, changes nothing. -/
theorem commit_again {m m' : Mem} {q : Ptr} {s s' : Bool} (ha : m'.ambChoice = (m.commit q s).ambChoice)
    (hr : m'.ambRep = (m.commit q s).ambRep) : m'.commit q s' = m' := by
  cases q with
  | amb b₁ b₂ i t =>
    have hc : m'.choiceOf i ≠ none := by
      unfold Mem.choiceOf; rw [ha, hr]
      by_cases h : m.choiceOf i = none
      · simp [Mem.commit, h]
      · have e : m.commit (.amb b₁ b₂ i t) s = m := by simp only [Mem.commit, h, ↓reduceIte]
        rw [e]; exact h
    simp only [Mem.commit, hc, ↓reduceIte]
  | blk => rfl
  | addr => rfl

/-- Two resolutions of a pointer in one memory agree on the object and
offset (as `CStep.resolve_det`, which this file does not import). -/
private theorem resolve_same {m : Mem} {p : Ptr} {n n' al al' : Nat} {b b' : BlockId} {o o' : Nat}
    (h : m.Resolve p n al b o) (h' : m.Resolve p n' al' b' o') : b' = b ∧ o' = o := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- The memory a field's write left, from the read-back's side: the
composite still resolves at the same object, the pointer's choice is
committed, and the field's bytes still have no volatile bit. -/
theorem bfreadback_facts {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {b o} (hat : C.BFAt cs m c i q bf b o)
    (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf)) {x m₁}
    (hw : (m.commit q true).BFWrite bf b o x m₁) :
    m₁.Resolve (m₁.norm q) sz 1 b o ∧ m₁.commit q true = m₁ ∧
      NoVolHit m₁ b (o + C.bfCoverOff bf) (C.bfCoverLen bf) := by
  obtain ⟨-, -, -, hsz, -, h0, hwd, hs, hcov⟩ := bfAcc_spec hacc
  obtain ⟨mb, sz', k, -, -, -, hsz', hres⟩ := hat
  rw [hsz] at hsz'; cases hsz'
  have hpos : 0 < sz := by simp only [bfCoverLen] at hcov; omega
  have rc := Bridge.resolve_commit hpos hres
  cases hw with
  | mk hb he hb₁ hfill =>
    rename_i blk m' blk₁ fill
    have hg := Bridge.exposeFrags_grow he
    have hk := (Bridge.Keeps.ofGrow hg).trans (Bridge.Keeps.setBytes hb₁ (o + bfCoverOff bf)
      ((bfMerge bf (fillIndet ((Mem.bfBytes blk₁ bf o).map m'.intByte) fill) x).map .int))
    have hk₀ : Bridge.Keeps m (m.commit q true) := Bridge.Keeps.ofBlocks (Bridge.commit_blocks' m q true)
    refine ⟨?_, commit_again (m := m) (s' := true) hg.amb hg.rep, noVolHit_keeps (hk₀.trans hk) hnv⟩
    rw [Mem.norm_update_setBytes hb₁, hg.norm]
    exact resolve_keeps hk rc

/-- **The read-back's step** (`Lower.bfStoreI`, after `bfstore_sim`):
where C wrote `x` to the field through `q` (`C.BFAt`, `Mem.BFWrite`
after `Mem.commit`), the lowering's `bfload` of the field through `q`
steps in the memory the write left, exposing nothing, to
`.int (bfWrap bf x)`. -/
theorem bfreadback_sim {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {b o} (hat : C.BFAt cs m c i q bf b o)
    (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf)) {x m₁}
    (hw : (m.commit q true).BFWrite bf b o x m₁) {X : Cfg.Ctx} {ρ : Cfg.Temps} {p : Expr .ptr}
    (hp : p.eval X ρ = some (.ptr q)) (t : Temp (.int w s)) :
    InstrStep X ρ (.bfload t p bf sz) m₁ (ρ.set ⟨_, t⟩ (.int (bfWrap bf x))) m₁ := by
  obtain ⟨-, -, -, -, -, h0, hwd, hs, hcov⟩ := bfAcc_spec hacc
  obtain ⟨hres, hcm, hnv₁⟩ := bfreadback_facts hacc hat hnv hw
  exact .bfload ⟨h0, hcov⟩ (bfValue_fits h0 hwd hs) hp hres hnv₁ (by rw [hcm]; exact bfRead_of_bfWrite hw)

/-- **The read-back's step is the only one**: in the memory the write
left, every step of the `bfload` sets the temporary to
`.int (bfWrap bf x)` and leaves the memory as it is
(`bfRead_of_bfWrite_eq`). -/
theorem bfreadback_det {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {b o} (hat : C.BFAt cs m c i q bf b o)
    (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf)) {x m₁}
    (hw : (m.commit q true).BFWrite bf b o x m₁) {X : Cfg.Ctx} {ρ : Cfg.Temps} {p : Expr .ptr}
    (hp : p.eval X ρ = some (.ptr q)) (t : Temp (.int w s)) {ρ' m'}
    (h : InstrStep X ρ (.bfload t p bf sz) m₁ ρ' m') :
    ρ' = ρ.set ⟨_, t⟩ (.int (bfWrap bf x)) ∧ m' = m₁ := by
  obtain ⟨hres, hcm, -⟩ := bfreadback_facts hacc hat hnv hw
  cases h with
  | bfload _ _ hp' hres' _ hrd =>
    rw [hp] at hp'; cases hp'
    obtain ⟨rfl, rfl⟩ := resolve_same hres hres'
    rw [hcm] at hrd
    obtain ⟨hm, hv⟩ := bfRead_of_bfWrite_eq hw hrd
    subst hv
    exact ⟨rfl, hm⟩

end

end VerifiedCC.Proof.Lower
