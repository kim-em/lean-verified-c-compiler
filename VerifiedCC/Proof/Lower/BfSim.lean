/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.IR.Instr.Sem

/-!
# The bit-field accesses of the lowered code, against C's

docs/design/BITFIELDS.md, PR BF-4a: each bit-field instruction the
lowering emits (`LowRAt.bfload`, `bfassign`, `bfcompound`, `bfincDec`)
is matched by C's read or write of the field with the same value and
memory. The IR rules are C's (`InstrStep.bfload` and `bfstore` are
`Mem.Resolve`, `Mem.commit`, `Mem.BFRead` and `Mem.BFWrite`, as
`C.BFAt` resolves the object), so these are the instruction-level
facts, which use no typing:

* `bfAcc_spec`: the access `Lower.bfAcc` admits is of a non-volatile
  bit-field member of the structure or union, of its size, whose values
  fit the lowered type;
* `bfValue_fits`: every value of such a field fits that type
  (`Instr.bfload`'s `Sty.IntFits` premise);
* `bfload_sim`, `bfstore_sim`: where C reads (`Red.bfLoad`, and the
  read of `bfCompound` and `bfIncDec`) or writes (`Red.bfAssign`,
  `bfAssignIndet`, and the write of `bfCompound` and `bfIncDec`) the
  field, the lowered instruction does the same.

The premise the lowered instructions add, that no byte that holds the
field has a volatile bit (`NoVolHit`, BF-1's ruling: byte granularity),
is a premise here, which BF-5's admission supplies (the intake keeps a
volatile neighbour out, docs/design/BITFIELDS.md, section 4). BF-4b
matches the runs, the read-back after a store included.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- **The access the lowering admits** (`Lower.bfAcc`): a non-volatile
bit-field member `bf` of the structure or union `c` of `sz` bytes,
whose bytes lie within them, of positive width at most that of the
lowered type `.int w s` of its declared type, and signed as it is. -/
theorem bfAcc_spec {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (h : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s)) :
    bty.quals.volatile = false ∧ xv = false ∧ (∃ mb, C.memberOf cs c i = some mb ∧ mb.bitField = some bf) ∧
      C.compSize cs c = some sz ∧ styOf? es T bty.ty fl = some (.int w s) ∧
      0 < bf.width ∧ bf.width ≤ w.n ∧ bf.signed = s ∧ C.bfCoverOff bf + C.bfCoverLen bf ≤ sz := by
  unfold bfAcc at h
  split at h
  · cases h
  · rename_i hv
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
    split at h
    · rename_i mb sz' w' s' hm hc hs
      split at h
      · rename_i bf' hb
        split at h
        · rename_i hcond
          cases h
          exact ⟨hv.1, hv.2, ⟨mb, hm, hb⟩, hc, hs, hcond⟩
        · cases h
      · cases h
    · cases h

/-- Every value of a field of positive width at most `w`'s, signed as
`.int w s` is, fits that type. -/
theorem bfValue_fits {bf : BitFieldLayout} {w : Bits} {s : Bool} (h0 : 0 < bf.width) (hw : bf.width ≤ w.n)
    (hs : bf.signed = s) (ints : List (BitVec 8)) : Sty.IntFits w s (C.bfValue bf ints) := by
  subst hs
  have hp : 2 ^ bf.width ≤ 2 ^ w.n := Nat.pow_le_pow_right (by decide) hw
  unfold C.bfValue Sty.IntFits
  cases hsg : bf.signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := Nat.mod_lt (C.natOfBytes ints / 2 ^ C.bfShift bf) (Nat.two_pow_pos bf.width)
    constructor
    · exact Int.natCast_nonneg _
    · exact_mod_cast Nat.lt_of_lt_of_le this hp
  · simp only [↓reduceIte, C.FitsSigned]
    have h1 := @BitVec.le_two_mul_toInt _ (BitVec.ofNat bf.width (C.natOfBytes ints / 2 ^ C.bfShift bf % 2 ^ bf.width))
    have h2 := @BitVec.two_mul_toInt_lt _ (BitVec.ofNat bf.width (C.natOfBytes ints / 2 ^ C.bfShift bf % 2 ^ bf.width))
    have hn : 0 < w.n := Nat.lt_of_lt_of_le h0 hw
    have e1 : (2 : Int) ^ w.n = 2 * 2 ^ (w.n - 1) := by
      have : w.n = (w.n - 1) + 1 := by omega
      rw [this, Int.pow_succ]; simp only [Nat.add_sub_cancel]; rw [Int.mul_comm]
    have e2 : ((2 ^ bf.width : Nat) : Int) ≤ (2 : Int) ^ w.n := by exact_mod_cast hp
    push_cast at e2
    constructor <;> omega

/-- **The load** (`LowRAt.bfload`, and the read of `bfcompound` and
`bfincDec`): where C reads the field (`C.BFAt`, `Mem.BFRead` after
`Mem.commit`, as `Red.bfLoad`), the lowered `bfload` reads the same
value, to the same memory. -/
theorem bfload_sim {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {b o} (hat : C.BFAt cs m c i q bf b o)
    (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf)) {m₁ v}
    (hr : (m.commit q true).BFRead bf b o m₁ v) {X : Cfg.Ctx} {ρ : Cfg.Temps} {p : Expr .ptr}
    (hp : p.eval X ρ = some (.ptr q)) (x : Temp (.int w s)) :
    InstrStep X ρ (.bfload x p bf sz) m (ρ.set ⟨_, x⟩ v) m₁ := by
  obtain ⟨-, -, -, hsz, -, h0, hw, hs, hcov⟩ := bfAcc_spec hacc
  obtain ⟨mb, sz', k, -, -, -, hsz', hres⟩ := hat
  rw [hsz] at hsz'; cases hsz'
  exact .bfload ⟨h0, hcov⟩ (bfValue_fits h0 hw hs) hp hres hnv hr

/-- **The store** (`LowRAt.bfassign`, and the write of `bfcompound` and
`bfincDec`): where C writes `x` to the field (`C.BFAt`, a writable block,
`Mem.BFWrite` after `Mem.commit`, as `Red.bfAssign` and `bfAssignIndet`),
the lowered `bfstore` of a value `v` that stores `x` (`BFStoreVal`: `v`
itself, or any value of the field's width for an indeterminate `v`)
writes the same memory. -/
theorem bfstore_sim {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {b o blk} (hat : C.BFAt cs m c i q bf b o) (hblk : m.blocks b = some blk)
    (hwr : blk.BFWritable bf o) (hnv : NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf)) {x m₁}
    (hw : (m.commit q true).BFWrite bf b o x m₁) {X : Cfg.Ctx} {ρ : Cfg.Temps} {p : Expr .ptr}
    (hp : p.eval X ρ = some (.ptr q)) {e : Expr (.int w s)} {v} (he : e.eval X ρ = some v)
    (hv : BFStoreVal bf v x) :
    InstrStep X ρ (.bfstore p e bf sz false) m ρ m₁ := by
  obtain ⟨-, -, -, hsz, -, h0, -, -, hcov⟩ := bfAcc_spec hacc
  obtain ⟨mb, sz', k, -, -, -, hsz', hres⟩ := hat
  rw [hsz] at hsz'; cases hsz'
  exact .bfstore ⟨h0, hcov⟩ hp he hv hres hblk hwr hnv hw

end VerifiedCC.Proof.Lower
