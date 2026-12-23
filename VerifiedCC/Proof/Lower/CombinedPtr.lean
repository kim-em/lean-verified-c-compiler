/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Combined
import VerifiedCC.Proof.Lower.VolAccess

/-!
# The combined pointer redexes, between the lowered load and store

`Red.ptrCompound` (`p += n`, `p -= n`) and `Red.ptrIncDec` (`p++`, `--p`,
...) load a pointer, add a scaled offset and store in one C step. Their
lowering is a `load`, the offset (for `+=`/`-=`: a conversion to
`ptrdiff_t`, and a negation for `-=`), a `ptrAdd` and a `store`. As for
the integer forms (`Combined.lean`), between the lowered load and the
lowered store the C semantics has not stepped; here the lowered memory
changes twice, at the load (`m₁`) and at the `ptrAdd` (`commitAdd`), and
`PtrStage` records the code still to run, the temporaries and the lowered
memory. The lemmas:

* the lowered load (`load_inv`) starts the stages (`ptrCompound_start`,
  `ptrIncDec_start`); for `+=`/`-=` the operands' accesses may conflict
  with the read, which is undefined (`ptrCompound_conflict`);
* each instruction before the store continues them (`ptrStage_step`);
* an instruction with no step means the load's result has no completion
  (`ptrStage_stuck`), so the redex is undefined (`CombinedLoadUB`:
  `ptrCompound_wrong`, `ptrIncDec_wrong`);
* the lowered `store` is the C step (`ptrCompound_store`,
  `ptrIncDec_store`), or the redex is undefined.

The C offset is an unbounded integer; the lowered one a 64-bit
`ptrdiff_t`. The stages take as a premise that the integer operand and
its negation are in the range of `ptrdiff_t` (`OffFits`). It holds for an
index of a type narrower than 64 bits, which the match relation records
in range of its type (`TyOK`, `offFits_of_intFits`); otherwise the index
is at least `2 ^ 63` in size, and at a positive element size C's pointer
arithmetic has no result, the blocks of a memory with the invariants
fitting the address space (`ptrAdd_none_of_not_offFits`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

/-- The integer operand of pointer arithmetic, and its negation, fit
`ptrdiff_t`. -/
def OffFits (y : Int) : Prop := C.FitsSigned 64 y ∧ C.FitsSigned 64 (-y)

/-- An index of a type narrower than 64 bits, in range of it, fits. -/
theorem offFits_of_intFits {w : Bits} {s : Bool} {y : Int} (h : Sty.IntFits w s y) (hw : w ≠ .b64) : OffFits y := by
  cases w <;> cases s <;> first | exact absurd rfl hw |
    (simp only [Sty.IntFits, C.FitsSigned, Bits.n, Bool.false_eq_true, ite_false, ite_true] at h
     simp only [OffFits, C.FitsSigned]; omega)

/-- An index that does not fit is at least `2 ^ 63` in size. -/
theorem big_of_not_offFits {y : Int} (h : ¬ OffFits y) : 2 ^ 63 ≤ y ∨ y ≤ -2 ^ 63 := by
  simp only [OffFits, C.FitsSigned] at h; omega

/-- The blocks of a memory with the invariants fit the address space. -/
theorem block_size_le {M : C.Mem} (hw : C.MInv M) {b : C.BlockId} {blk : C.Block} (hb : M.blocks b = some blk) :
    blk.size ≤ C.Mem.addrBound := by
  obtain ⟨pl, hc⟩ := hw.consistent
  have := (hc.1 b blk hb).2.2.1.2.1
  omega

/-- **Pointer arithmetic by more than the address space** has no result. -/
theorem ptrAdd_none_big {M : C.Mem} (hw : C.MInv M) {p q : C.Ptr} {k : Int}
    (hk : (C.Mem.addrBound : Int) < k ∨ k < -(C.Mem.addrBound : Int)) : ¬ M.PtrAdd p k q := by
  intro h
  cases h with
  | blk hb _ _ h1 h2 h3 => have := block_size_le hw hb; omega
  | ambZero => omega
  | ambUp hb _ _ h2 => have := block_size_le hw hb; omega
  | ambDown hb _ _ h2 => have := block_size_le hw hb; omega

/-- **An index that does not fit `ptrdiff_t`** gives pointer arithmetic
with no result, at a positive element size. -/
theorem ptrAdd_none_of_not_offFits {M : C.Mem} (hw : C.MInv M) {p q : C.Ptr} {y : Int} {sz : Nat} (sub : Bool)
    (hy : ¬ OffFits y) (hsz : 0 < sz) : ¬ M.PtrAdd p ((if sub then -y else y) * sz) q := by
  apply ptrAdd_none_big hw
  have hb : C.Mem.addrBound = 2 ^ 47 := rfl
  rw [hb]
  have h1 : (1 : Int) ≤ sz := by omega
  have key : ∀ d : Int, (2 ^ 63 ≤ d ∨ d ≤ -2 ^ 63) → (2 ^ 47 : Int) < d * sz ∨ d * sz < -(2 ^ 47 : Int) := by
    intro d hd
    rcases hd with hd | hd
    · left
      have : d * 1 ≤ d * sz := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      omega
    · right
      have : d * sz ≤ d * 1 := Int.mul_le_mul_of_nonpos_left (by omega) h1
      omega
  have := big_of_not_offFits hy
  cases sub
  · simpa using key y this
  · simpa using key (-y) (by omega)

theorem convTo_b64 {y : Int} (h : C.FitsSigned 64 y) : convTo .b64 true y = y := by
  simp only [convTo, ite_true, C.wrapS, Bits.n, BitVec.toInt_ofInt]
  obtain ⟨h₁, h₂⟩ := h
  exact Int.bmod_eq_of_le (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)

theorem constOf_pm1 {G : Cfg.Ctx} {ρ : Cfg.Temps} (inc : Bool) :
    (constOf .b64 true (if inc then 1 else -1)).eval G ρ = some (.int (if inc then 1 else -1)) := by
  cases inc <;> rfl

/-- Pointer arithmetic has one result. -/
theorem ptrAdd_det {m : C.Mem} {p : C.Ptr} {k : Int} {q q' : C.Ptr} (h : m.PtrAdd p k q) (h' : m.PtrAdd p k q') :
    q' = q := by
  cases h with
  | blk => cases h'; rfl
  | ambZero => cases h' <;> first | rfl | omega
  | ambUp => cases h' <;> first | rfl | omega
  | ambDown hb _ _ _ => cases h' with
    | ambDown hb' => rw [hb] at hb'; cases hb'; rfl
    | _ => omega

theorem eval_neg_set {G : Cfg.Ctx} {ρ : Cfg.Temps} {j : Nat} {y : Int} (hf : C.FitsSigned 64 (-y)) :
    (Expr.un .neg (.temp (⟨j⟩ : Temp .offset))).eval G (ρ.set ⟨.offset, ⟨j⟩⟩ (.int y)) = some (.int (-y)) := by
  have : C.FitsSigned Bits.b64.n (-y) := hf
  simp [Expr.eval, Cfg.Temps.set, IR.asInt, IntUn.op, C.intUnary, C.checkS, this]

section Stages
variable (G : Cfg.Ctx) (ρ : Cfg.Temps) (n : Nat) (a : Expr .ptr) (al sz : Nat) (x : C.Val) (m₁ : C.Mem)

/-- The `ptrAdd` and the `store` that end the lowered code. -/
def ptrTail (k : Expr .offset) (xt : Nat) : List St :=
  [.instr (.ptrAdd ⟨xt⟩ (.temp ⟨n⟩) k sz none), .instr (.store a (.temp (⟨xt⟩ : Temp .ptr)) al)]

/-- The temporaries once the load has given `x`. -/
def ptrT₁ : Cfg.Temps := ρ.set ⟨.ptr, ⟨n⟩⟩ x

/-- **The stages of a combined pointer redex** of C offset `δ`, after
the lowered load of `x` (into temporary `n`, from temporaries `ρ`, the
lowered memory then `m₁`): the code still to run, the temporaries and
the lowered memory. -/
inductive PtrStage (δ : Int) : List St → Cfg.Temps → C.Mem → Prop
  /-- `p += i`: the conversion of `i` to `ptrdiff_t` to run. -/
  | add₀ {w s} {ek : Expr (.int w s)} {y : Int} : ek.eval G ρ = some (.int y) → ReadsBelow n ek → δ = y →
      C.FitsSigned 64 y →
      PtrStage δ (.instr (.set (⟨n + 1⟩ : Temp .offset) (.conv ek)) :: ptrTail n a al sz (.temp ⟨n + 1⟩) (n + 2))
        (ptrT₁ ρ n x) m₁
  /-- `p -= i`: the conversion and the negation to run. -/
  | sub₀ {w s} {ek : Expr (.int w s)} {y : Int} : ek.eval G ρ = some (.int y) → ReadsBelow n ek → δ = -y →
      OffFits y →
      PtrStage δ (.instr (.set (⟨n + 1⟩ : Temp .offset) (.conv ek)) ::
        .instr (.set (⟨n + 2⟩ : Temp .offset) (.un .neg (.temp ⟨n + 1⟩))) :: ptrTail n a al sz (.temp ⟨n + 2⟩) (n + 3))
        (ptrT₁ ρ n x) m₁
  /-- `p -= i`: the negation to run. -/
  | sub₁ {y : Int} : δ = -y → OffFits y →
      PtrStage δ (.instr (.set (⟨n + 2⟩ : Temp .offset) (.un .neg (.temp ⟨n + 1⟩))) ::
        ptrTail n a al sz (.temp ⟨n + 2⟩) (n + 3))
        ((ptrT₁ ρ n x).set ⟨.offset, ⟨n + 1⟩⟩ (.int y)) m₁
  /-- The offset ready: the `ptrAdd` to run. -/
  | ready {k : Expr .offset} {xt : Nat} {ρ' : Cfg.Temps} : AgreeBelow (n + 1) (ptrT₁ ρ n x) ρ' → n < xt →
      k.eval G ρ' = some (.int δ) → PtrStage δ (ptrTail n a al sz k xt) ρ' m₁
  /-- The `ptrAdd` done: the `store` to run. -/
  | stored {xt : Nat} {ρ' : Cfg.Temps} {q q' : C.Ptr} : AgreeBelow (n + 1) (ptrT₁ ρ n x) ρ' →
      (Expr.temp (⟨xt⟩ : Temp .ptr)).eval G ρ' = some (.ptr q') → x = .ptr q →
      m₁.PtrAdd (m₁.norm q) (δ * sz) q' →
      PtrStage δ [.instr (.store a (.temp (⟨xt⟩ : Temp .ptr)) al)] ρ' (m₁.commitAdd q (δ * sz))

end Stages

section Lemmas
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n : Nat} {a : Expr .ptr} {al sz : Nat}
  {x : C.Val} {m m₁ : C.Mem} {δ : Int} {T : Target} {r : Bool} {kd : C.TouchKind}

/-- The rest of a combined pointer redex after its load: `PtrCompoundTail`
and `PtrIncDecTail` at their offsets. -/
def PTail (r : Bool) (kd : C.TouchKind) (δ : Int) (sz : Nat) (p : C.Ptr) (fp : C.Footprint) (al b off : Nat) (m₁ : C.Mem) (x : C.Val) : Prop :=
  ∃ q q' m₂, x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) (δ * sz) q' ∧
    (m₁.commitAdd q (δ * sz)).Store .ptr al p (.ptr q') b off m₂ ∧ ¬ C.WriteClash fp ⟨true, b, off, 8, false, false, r, kd⟩

theorem ptrCompoundTail_iff {sub : Bool} {p : C.Ptr} {y : Int} {f₁ f₂ : C.Footprint} {b off : Nat} :
    PtrCompoundTail r kd sz sub p y f₁ f₂ al b off m₁ x ↔ PTail r kd (if sub then -y else y) sz p (f₁ ++ f₂) al b off m₁ x :=
  Iff.rfl

theorem ptrIncDecTail_iff {inc : Bool} {p : C.Ptr} {fp : C.Footprint} {b off : Nat} :
    PtrIncDecTail r kd inc sz p fp al b off m₁ x ↔ PTail r kd (if inc then 1 else -1) sz p fp al b off m₁ x :=
  Iff.rfl

/-- The stages keep the temporaries below the loaded one. -/
theorem ptrStage_agree {cs : List St} {ρ' : Cfg.Temps} {m' : C.Mem}
    (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') : AgreeBelow n ρ ρ' := by
  have h₀ : AgreeBelow n ρ (ptrT₁ ρ n x) := agree_set (Nat.le_refl _) _
  cases h with
  | add₀ | sub₀ => exact h₀
  | sub₁ => exact h₀.trans (agree_set (by omega) _)
  | ready hag => exact h₀.trans (hag.mono (by omega))
  | stored hag => exact h₀.trans (hag.mono (by omega))

/-- The loaded value stays in its temporary through the stages. -/
theorem ptrStage_loaded {cs : List St} {ρ' : Cfg.Temps} {m' : C.Mem}
    (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') : (Expr.temp (⟨n⟩ : Temp .ptr)).eval G ρ' = some x := by
  have h₀ : (Expr.temp (⟨n⟩ : Temp .ptr)).eval G (ptrT₁ ρ n x) = some x := eval_temp_set
  cases h with
  | add₀ | sub₀ => exact h₀
  | sub₁ => rw [eval_temp_set_ne (by omega)]; exact h₀
  | ready hag | stored hag =>
    rw [← eval_agree hag _ (ReadsBelow.temp (Nat.lt_succ_self n))]; exact h₀

/-- **An instruction of the stages before the store continues them.** -/
theorem ptrStage_step {cs cs' : List St} {i : Instr} {ρ' ρ'' : Cfg.Temps} {m' m'' : C.Mem}
    (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') (hc : cs = .instr i :: cs') (hne : cs' ≠ [])
    (hs : InstrStep G ρ' i m' ρ'' m'') : PtrStage G ρ n a al sz x m₁ δ cs' ρ'' m'' := by
  have hld := ptrStage_loaded h
  cases h with
  | add₀ he hr hd hf =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he' =>
      have hag : AgreeBelow n ρ (ptrT₁ ρ n x) := agree_set (Nat.le_refl _) _
      rw [Expr.eval, ← eval_agree hag _ hr, he] at he'
      simp only [IR.asInt, convTo_b64 hf, Option.some.injEq] at he'
      subst he' hd
      exact .ready (agree_set (Nat.le_refl _) _) (by omega) eval_temp_set
  | sub₀ he hr hd hf =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he' =>
      have hag : AgreeBelow n ρ (ptrT₁ ρ n x) := agree_set (Nat.le_refl _) _
      rw [Expr.eval, ← eval_agree hag _ hr, he] at he'
      simp only [IR.asInt, convTo_b64 hf.1, Option.some.injEq] at he'
      subst he'
      exact .sub₁ hd hf
  | sub₁ hd hf =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | set he' =>
      rw [eval_neg_set hf.2] at he'
      cases he'
      subst hd
      exact .ready ((agree_set (by omega) _).trans (agree_set (by omega) _)) (by omega) eval_temp_set
  | ready hag hxt hk =>
    simp only [ptrTail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | @ptrAdd _ _ _ _ q n' q' _ _ hp hk' _ hpa =>
      rw [hld] at hp; cases hp
      rw [hk] at hk'; cases hk'
      exact .stored (hag.trans (agree_set (by omega) _)) eval_temp_set rfl hpa
  | stored =>
    simp only [List.cons.injEq] at hc
    exact absurd hc.2.symm hne

/-- **An instruction of the stages with no step**: the load's result has
no completion. -/
theorem ptrStage_stuck {cs cs' : List St} {i : Instr} {ρ' : Cfg.Temps} {m' : C.Mem} {p : C.Ptr}
    {fp : C.Footprint} {b off : Nat} (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n a)
    (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') (hc : cs = .instr i :: cs')
    (hn : ¬ ∃ ρ'' m'', InstrStep G ρ' i m' ρ'' m'') (hnv : IR.NoVolHit m₁ b off C.Chunk.ptr.size) :
    ¬ PTail r kd δ sz p fp al b off m₁ x := by
  rintro ⟨q, q', m₂, rfl, hpa, hst, -⟩
  apply hn
  have hld := ptrStage_loaded h
  have hag := ptrStage_agree h
  cases h with
  | add₀ he hr _ hf =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hag' : AgreeBelow n ρ (ptrT₁ ρ n (.ptr q)) := agree_set (Nat.le_refl _) _
    exact ⟨_, _, .set (v := .int (convTo .b64 true _)) (by rw [Expr.eval, ← eval_agree hag' _ hr, he]; rfl)⟩
  | sub₀ he hr _ hf =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hag' : AgreeBelow n ρ (ptrT₁ ρ n (.ptr q)) := agree_set (Nat.le_refl _) _
    exact ⟨_, _, .set (v := .int (convTo .b64 true _)) (by rw [Expr.eval, ← eval_agree hag' _ hr, he]; rfl)⟩
  | @sub₁ y _ hf =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, _, .set (v := .int (-y)) (eval_neg_set hf.2)⟩
  | ready _ _ hk =>
    simp only [ptrTail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨_, _, .ptrAdd hld hk (fun _ h => by cases h) hpa⟩
  | stored _ hx hq =>
    cases hq
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rename_i q₀' hpa₀
    cases ptrAdd_det hpa hpa₀
    exact ⟨_, _, .store (by rw [← eval_agree hag _ hra]; exact ha) hx hst (hnv.keep (VolKeep.commitAdd _ _ _))⟩

/-- **The lowered store of the stages**: the lowered memory after it is
the store of the computed pointer into the memory after the `ptrAdd`. -/
theorem ptrStage_store {cs : List St} {i : Instr} {ρ' ρ'' : Cfg.Temps} {m' m₂ : C.Mem} {p : C.Ptr}
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n a)
    (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') (hc : cs = [.instr i]) (hs : InstrStep G ρ' i m' ρ'' m₂) :
    ρ'' = ρ' ∧ ∃ xt q q' b off, (Expr.temp (⟨xt⟩ : Temp .ptr)).eval G ρ' = some (.ptr q') ∧ x = .ptr q ∧
      m₁.PtrAdd (m₁.norm q) (δ * sz) q' ∧ (m₁.commitAdd q (δ * sz)).Store .ptr al p (.ptr q') b off m₂ ∧
      cs = [.instr (.store a (.temp (⟨xt⟩ : Temp .ptr)) al)] := by
  have hag := ptrStage_agree h
  cases h with
  | add₀ | sub₀ | sub₁ | ready => simp [ptrTail] at hc
  | @stored xt _ q q' _ hx hq hpa =>
    simp only [List.cons.injEq, Lc.Stmt.instr.injEq, and_true] at hc
    subst hc
    cases hs with
    | store hp he hst =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      rw [hx] at he; cases he
      exact ⟨rfl, xt, q, q', _, _, hx, hq, hpa, hst, rfl⟩

/-- **The stages of `p += i`, `p -= i` begin** after the lowered load:
the lowered code that follows is the offset's (`PtrAddR`) and the
store. -/
theorem ptrCompound_start {sub : Bool} {vi : AExpr} {cx : List St} {xr : Expr .ptr} {n₃ : Nat} {y : Int}
    (hx : PtrAddR (.temp ⟨n⟩) sz vi sub (n + 1) cx xr n₃) (hy : vi.2.eval G ρ = some (.int y))
    (hr : ReadsBelow n vi.2) (hf : OffFits y) :
    PtrStage G ρ n a al sz x m₁ (if sub then -y else y) (cx ++ [.instr (.store a xr al)]) (ptrT₁ ρ n x) m₁ := by
  cases hx with
  | add => exact .add₀ hy hr rfl hf.1
  | sub => exact .sub₀ hy hr rfl hf

/-- **The stages of `++`/`--` on a pointer begin** after the lowered
load. -/
theorem ptrIncDec_start (inc : Bool) :
    PtrStage G ρ n a al sz x m₁ (if inc then 1 else -1)
      [.instr (.ptrAdd ⟨n + 1⟩ (.temp ⟨n⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
        .instr (.store a (.temp (⟨n + 1⟩ : Temp .ptr)) al)] (ptrT₁ ρ n x) m₁ :=
  .ready (G := G) (k := constOf .b64 true (if inc then 1 else -1)) (AgreeBelow.refl _) (Nat.lt_succ_self n)
    (constOf_pm1 inc)

section Redexes
variable {l i : Ast.Expr} {sub pre inc : Bool} {ty : QualType} {p : C.Ptr} {y : Int} {f₁ f₂ fp : C.Footprint}
  {b off : Nat}

/-- The redex of `p += i`, `p -= i`. -/
abbrev ptrCompRedex (l i : Ast.Expr) (sz : Nat) (sub : Bool) (ty : QualType) (p : C.Ptr) (f₁ : C.Footprint)
    (y : Int) (f₂ : C.Footprint) : C.RExpr :=
  .op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int y) f₂]

/-- The redex of `++`/`--` on a pointer. -/
abbrev ptrIncRedex (pre inc : Bool) (l : Ast.Expr) (sz : Nat) (ty : QualType) (p : C.Ptr) (fp : C.Footprint) :
    C.RExpr :=
  .op (.ptrIncDec pre inc l sz) ty [.loc p fp]

/-- **`p += i` with conflicting operand accesses** (the read of `p`
against the writes of `i`): undefined. -/
theorem ptrCompound_conflict {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hl : m.LoadV .ptr al p b off m₁ x)
    (hnc : ¬ C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩ f₂) :
    C.RedWrong ⟨L, A⟩ (ptrCompRedex l i sz sub ty p f₁ y f₂) m := by
  subst hT hE
  refine .inl ⟨⟨fun k hk => ?_, hv, by rw [hacc]; rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  · refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) fun r' m' hr hnp => ?_
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
    | ptrCompound _ hacc' hnc' hl' =>
      obtain ⟨rfl, rfl⟩ := loadV_resolve hl hl'
      exact hnc hnc'

/-- **`p += i` is undefined** if the load's result has no completion. -/
theorem ptrCompound_wrong {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩ f₂)
    (hl : m.LoadV .ptr al p b off m₁ x) (ht : ¬ PTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) (if sub then -y else y) sz p (f₁ ++ f₂) al b off m₁ x) :
    C.RedWrong ⟨L, A⟩ (ptrCompRedex l i sz sub ty p f₁ y f₂) m := by
  subst hT hE
  exact (combinedLoadUB ⟨L, A⟩).ptrCompound hw hpos hv hacc hnc hl ht

/-- **`++`/`--` on a pointer is undefined** if the load's result has no
completion. -/
theorem ptrIncDec_wrong {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hl : m.LoadV .ptr al p b off m₁ x)
    (ht : ¬ PTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) (if inc then 1 else -1) sz p fp al b off m₁ x) :
    C.RedWrong ⟨L, A⟩ (ptrIncRedex pre inc l sz ty p fp) m := by
  subst hT hE
  exact (combinedLoadUB ⟨L, A⟩).ptrIncDec hw hpos hv hacc hl ht

/-- **The lowered store of `p += i` is the C step**, in the memory before
the combined step, with the memory after the lowered store; or the redex
is undefined. Its value is the stored pointer. -/
theorem ptrCompound_store {es : Array LeanCFrontend.Ast.EnumInfo} {cs : List St} {ins : Instr} {ρ' ρ'' : Cfg.Temps} {m' m₂ : C.Mem}
    (hT : L.target = T) (hE : L.enums A.unit = es) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩ f₂)
    (hl : m.LoadV .ptr al p b off m₁ x) (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n a)
    (h : PtrStage G ρ n a al sz x m₁ (if sub then -y else y) cs ρ' m') (hc : cs = [.instr ins])
    (hs : InstrStep G ρ' ins m' ρ'' m₂) :
    (ρ'' = ρ' ∧ ∃ xt q', cs = [.instr (.store a (.temp (⟨xt⟩ : Temp .ptr)) al)] ∧
      (Expr.temp (⟨xt⟩ : Temp .ptr)).eval G ρ' = some (.ptr q') ∧
      C.Red ⟨L, A⟩ (ptrCompRedex l i sz sub ty p f₁ y f₂) m
        (.val (.ptr q') (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩])) m₂) ∨
      C.RedWrong ⟨L, A⟩ (ptrCompRedex l i sz sub ty p f₁ y f₂) m := by
  obtain ⟨rfl, xt, q, q', b', off', hx, rfl, hpa, hst, hcs⟩ := ptrStage_store ha hra h hc hs
  by_cases ht : PTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) (if sub then -y else y) sz p (f₁ ++ f₂) al b off m₁ (.ptr q)
  · obtain ⟨q₀, q₀', m₂', hq, hpa', hst', hwc⟩ := ht
    cases hq
    cases ptrAdd_det hpa hpa'
    obtain ⟨rfl, rfl⟩ := store_resolve hst' hst
    subst hT hE
    exact .inl ⟨rfl, xt, q', hcs, hx, .ptrCompound hv hacc hnc hl hpa hst hwc⟩
  · exact .inr (ptrCompound_wrong hT hE hw hpos hv hacc hnc hl ht)

/-- **The lowered store of `++`/`--` on a pointer is the C step**, or the
redex is undefined. The value is the new pointer for a prefix operator,
the loaded one for a postfix one. -/
theorem ptrIncDec_store {es : Array LeanCFrontend.Ast.EnumInfo} {cs : List St} {ins : Instr} {ρ' ρ'' : Cfg.Temps} {m' m₂ : C.Mem}
    (hT : L.target = T) (hE : L.enums A.unit = es) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hl : m.LoadV .ptr al p b off m₁ x)
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n a)
    (h : PtrStage G ρ n a al sz x m₁ (if inc then 1 else -1) cs ρ' m') (hc : cs = [.instr ins])
    (hs : InstrStep G ρ' ins m' ρ'' m₂) :
    (ρ'' = ρ' ∧ ∃ xt q q', cs = [.instr (.store a (.temp (⟨xt⟩ : Temp .ptr)) al)] ∧
      (Expr.temp (⟨xt⟩ : Temp .ptr)).eval G ρ' = some (.ptr q') ∧ x = .ptr q ∧
      C.Red ⟨L, A⟩ (ptrIncRedex pre inc l sz ty p fp) m
        (.val (.ptr (if pre then q' else q)) (fp ++ [⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩])) m₂) ∨
      C.RedWrong ⟨L, A⟩ (ptrIncRedex pre inc l sz ty p fp) m := by
  obtain ⟨rfl, xt, q, q', b', off', hx, rfl, hpa, hst, hcs⟩ := ptrStage_store ha hra h hc hs
  by_cases ht : PTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) (if inc then 1 else -1) sz p fp al b off m₁ (.ptr q)
  · obtain ⟨q₀, q₀', m₂', hq, hpa', hst', hwc⟩ := ht
    cases hq
    cases ptrAdd_det hpa hpa'
    obtain ⟨rfl, rfl⟩ := store_resolve hst' hst
    subst hT hE
    exact .inl ⟨rfl, xt, q, q', hcs, hx, rfl, .ptrIncDec hv hacc hl hpa hst hwc⟩
  · exact .inr (ptrIncDec_wrong hT hE hw hpos hv hacc hl ht)

end Redexes

end Lemmas

end VerifiedCC.Proof.Lower
