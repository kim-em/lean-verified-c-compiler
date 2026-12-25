/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok

/-!
# Registers holding the temporaries a function mentions

An `Mx` activation's registers hold anything at entry; the entry block
zeroes the registers of the temporaries live at the entry, and the
simulation relates the registers to the temporaries of a flat activation
that holds zero in those and the registers' values in the others
(`Proof/Select/Live.lean`), on the temporaries the function mentions
but the write-only ones (`selTemps`: `funcTemps` without `wonlyB`'s,
destinations of a bitwise read-modify-write that nothing reads) only
(`RegsOn`). The tile lemmas, proved for a
relation on every temporary (`RegsHold`), apply to a flat activation whose
temporaries outside the set are taken from the registers (`mergeT`): the
flat semantics of code that mentions only temporaries of the set does not
see the difference (`feval_congr`, `instr_congr`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-- The registers of the temporaries in `S` hold `θ` in their low bits. -/
def RegsOn (S : List (Nat × Sty)) (θ : TempVals) (ρ : Regs) : Prop :=
  ∀ t (x : Temp t), (x.idx, t) ∈ S → low (width t) (ρ (tempReg x)) = θ t x

/-- Two flat temporary files agree on `S`. -/
def Agree (S : List (Nat × Sty)) (e₁ e₂ : FTemps) : Prop := ∀ i t, (i, t) ∈ S → e₁ t i = e₂ t i

theorem Agree.set {S : List (Nat × Sty)} {e₁ e₂ : FTemps} (h : Agree S e₁ e₂) {t : Sty} (x : Temp t)
    (v : BitVec t.width) : Agree S (e₁.set x v) (e₂.set x v) := by
  intro i t' hi
  simp only [FTemps.set]
  split
  · rfl
  · exact h i t' hi

/-- The flat temporaries `env` on `S`, the registers' values elsewhere. -/
def mergeT (S : List (Nat × Sty)) (env : FTemps) (ρ : Regs) : FTemps := fun t i =>
  if (i, t) ∈ S then env t i else ofW (low (width t) (ρ (tempReg (⟨i⟩ : Temp t))))

theorem mergeT_agree (S : List (Nat × Sty)) (env : FTemps) (ρ : Regs) : Agree S env (mergeT S env ρ) := by
  intro i t hi; simp [mergeT, hi]

theorem mergeT_hold {S : List (Nat × Sty)} {env : FTemps} {ρ : Regs} (h : RegsOn S (ofFTemps env) ρ) :
    RegsHold (ofFTemps (mergeT S env ρ)) ρ := by
  intro t x
  by_cases hx : (x.idx, t) ∈ S
  · simp only [ofFTemps, FTemps.get, mergeT, hx, ↓reduceIte]; exact h t x hx
  · simp only [ofFTemps, FTemps.get, mergeT, hx, ↓reduceIte, toW_ofW]

theorem RegsHold.regsOn_of_agree {S : List (Nat × Sty)} {e₁ e₂ : FTemps} {ρ : Regs}
    (h : RegsHold (ofFTemps e₂) ρ) (ha : Agree S e₁ e₂) : RegsOn S (ofFTemps e₁) ρ := by
  intro t x hx
  rw [h t x]; simp only [ofFTemps, FTemps.get, ha x.idx t hx]

theorem RegsOn.mono {S S' : List (Nat × Sty)} {θ : TempVals} {ρ : Regs} (h : RegsOn S θ ρ)
    (hs : ∀ p ∈ S', p ∈ S) : RegsOn S' θ ρ := fun t x hx => h t x (hs _ hx)

theorem RegsOn.frame {S : List (Nat × Sty)} {θ : TempVals} {k k' : Nat} {ρ ρ' : Regs} (h : RegsOn S θ ρ)
    (hf : Frame k k' ρ ρ') : RegsOn S θ ρ' := by
  intro t x hx; rw [hf _ (fun j _ _ => tempReg_ne_tmpReg x j)]; exact h t x hx

/-- Writing a flat value into a temporary's register. -/
theorem RegsOn.setFlat {S : List (Nat × Sty)} {env : FTemps} {ρ : Regs} (h : RegsOn S (ofFTemps env) ρ)
    {t : Sty} (x : Temp t) (v : BitVec t.width) :
    RegsOn S (ofFTemps (env.set x v)) (ρ.setW (width t) (tempReg x) (toW v)) := by
  intro t' y hy
  have := (mergeT_hold h).setFlat x v t' y
  rw [this]
  simp only [ofFTemps, FTemps.get]
  exact congrArg toW ((mergeT_agree S env ρ).set x v y.idx t' hy).symm

/-- Writing a full 64-bit register whose low bits are the flat value. -/
theorem RegsOn.setFull {S : List (Nat × Sty)} {env : FTemps} {ρ : Regs} (h : RegsOn S (ofFTemps env) ρ)
    {t : Sty} (x : Temp t) (v : BitVec t.width) (y : BitVec 64) (hy : low (width t) y = toW v) :
    RegsOn S (ofFTemps (env.set x v)) (ρ.set (tempReg x) y) := by
  intro t' z hz
  by_cases he : t' = t ∧ z.idx = x.idx
  · obtain ⟨rfl, hi⟩ := he
    obtain rfl : z = x := by cases z; cases x; simp_all
    simp [Regs.set_same, hy, ofFTemps, FTemps.get, FTemps.set]
  · have hne : tempReg z ≠ tempReg x := by
      intro e
      have := tempReg_inj e
      simp only [Sigma.mk.injEq] at this
      obtain ⟨rfl, hh⟩ := this
      exact he ⟨rfl, by rw [eq_of_heq hh]⟩
    rw [Regs.set_other _ _ hne, h t' z hz]
    simp only [ofFTemps, FTemps.get, FTemps.set, he, ↓reduceDIte]

/-! ### Flat evaluation sees only the temporaries an expression mentions -/

theorem feval_congr (sym : SymRef → Option Nat) (slot : SlotId → Option Nat) {e₁ e₂ : FTemps} :
    ∀ {t : Sty} (e : Expr t), (∀ p ∈ e.temps, e₁ p.2 p.1 = e₂ p.2 p.1) →
      e.feval sym slot e₁ = e.feval sym slot e₂ := by
  intro t e
  induction e with
  | temp x => intro h; simp only [Expr.feval, FTemps.get]; rw [h (x.idx, _) (by simp [Expr.temps])]
  | const | sym | slot | null => intro _; rfl
  | bin op a b iha ihb =>
      intro h; simp only [Expr.feval]
      rw [iha fun p hp => h p (by simp [Expr.temps, hp]), ihb fun p hp => h p (by simp [Expr.temps, hp])]
  | shift op a b iha ihb =>
      intro h; simp only [Expr.feval]
      rw [iha fun p hp => h p (by simp [Expr.temps, hp]), ihb fun p hp => h p (by simp [Expr.temps, hp])]
  | cmp op a b iha ihb =>
      intro h; simp only [Expr.feval]
      rw [iha fun p hp => h p (by simp [Expr.temps, hp]), ihb fun p hp => h p (by simp [Expr.temps, hp])]
  | un op a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]
  | lnot a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]
  | conv a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]
  | fconst => intro _; rfl
  | fneg a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]
  | fcmp op a b iha ihb =>
      intro h; simp only [Expr.feval]
      rw [iha fun p hp => h p (by simp [Expr.temps, hp]), ihb fun p hp => h p (by simp [Expr.temps, hp])]
  | ftruth a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]
  | itof a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]
  | ftoi a ih => intro h; simp only [Expr.feval]; rw [ih fun p hp => h p (by simp [Expr.temps, hp])]

section Congr

variable {FL : FlatLayout} {S : List (Nat × Sty)}

theorem eval_congr {fa : Cfg.FAct} {e₂ : FTemps} (hA : Agree S fa.temps e₂) {t : Sty} {e : Expr t}
    (hS : ∀ p ∈ e.temps, p ∈ S) : ({ fa with temps := e₂ } : Cfg.FAct).eval FL e = fa.eval FL e :=
  feval_congr _ _ e fun p hp => (hA p.1 p.2 (hS p hp)).symm

theorem evalList_congr {fa : Cfg.FAct} {e₂ : FTemps} (hA : Agree S fa.temps e₂) :
    ∀ {es : List AExpr}, (∀ p ∈ es.flatMap (·.2.temps), p ∈ S) →
      ({ fa with temps := e₂ } : Cfg.FAct).evalList FL es = fa.evalList FL es
  | [], _ => rfl
  | ⟨t, e⟩ :: es, hS => by
      have h1 : ∀ p ∈ e.temps, p ∈ S := fun p hp => hS p (by simp [hp])
      have h2 : ∀ p ∈ es.flatMap (·.2.temps), p ∈ S := fun p hp => hS p (by simp only [List.flatMap_cons]; exact List.mem_append_right _ hp)
      have ih := evalList_congr hA h2
      simp only [Cfg.FAct.evalList] at ih ⊢
      simp only [Expr.fevalList]
      rw [ih]
      have := eval_congr (FL := FL) hA h1
      simp only [Cfg.FAct.eval] at this
      rw [this]

/-- The flat step of an instruction sees only the temporaries it mentions. -/
theorem instr_congr {fa : Cfg.FAct} {e₂ : FTemps} (hA : Agree S fa.temps e₂) {i : IR.Instr}
    (hS : ∀ p ∈ i.temps, p ∈ S) {R W : Nat → Bool} {m m' : FMem} {temps : FTemps}
    (h : fa.instr FL R W m i = some (temps, m')) :
    ∃ temps', ({ fa with temps := e₂ } : Cfg.FAct).instr FL R W m i = some (temps', m') ∧ Agree S temps temps' := by
  cases i with
  | set x e =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨e₂.set x v, ?_, hA.set x v⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := e) (fun p hp => hS p (by simp [Instr.temps, hp])), hv]; rfl
  | load x p al =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, bs, hb, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv,
      Option.bind_eq_bind, Option.bind_some, hb]; rfl
  | store p e al =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | init p e al =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | ptrAdd x p n sc _ =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, c, hc, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := n) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hc,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrCmp x op p q =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])),
      eval_congr hA (e := q) (fun r hr => hS r (by simp [Instr.temps, hr])), hv, hw,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrDiff x p q sc =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨v, hv, w, hw, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i h0
      refine ⟨_, ?_, hA.set x _⟩
      simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])),
        eval_congr hA (e := q) (fun r hr => hS r (by simp [Instr.temps, hr])), hv, hw,
        Option.bind_eq_bind, Option.bind_some, h0, ↓reduceIte]; rfl
  | ptrToInt x p =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | intToPtr x e =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := e) (fun r hr => hS r (by simp [Instr.temps, hr])), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrTruth x p =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | copy d s n pad =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, m₁, hm, m₂, hz, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := d) (fun r hr => hS r (by simp [Instr.temps, hr])),
      eval_congr hA (e := s) (fun r hr => hS r (by simp [Instr.temps, hr])), hv, hw,
      Option.bind_eq_bind, Option.bind_some, hm, hz]; rfl
  | ptrAddDyn x p n sub st =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, c, hc, z, hz, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := n) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := st) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hc, hz,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | ptrDiffDyn x p q st =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨v, hv, w, hw, z, hz, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i h0
      refine ⟨_, ?_, hA.set x _⟩
      simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])),
        eval_congr hA (e := q) (fun r hr => hS r (by simp [Instr.temps, hr])),
        eval_congr hA (e := st) (fun r hr => hS r (by simp [Instr.temps, hr])), hv, hw, hz,
        Option.bind_eq_bind, Option.bind_some, h0, ↓reduceIte]; rfl
  | call | vload | vstore => simp [Cfg.FAct.instr] at h
  | aload x p al =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, bs, hb, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv,
      Option.bind_eq_bind, Option.bind_some, hb]; rfl
  | astore p e al =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | armw op x p e al =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, bs, hb, m₁, hm, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hb, hm]; rfl
  | afence =>
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e₂, rfl, hA⟩
  | bfload x p bf sz =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, hc, bs, hb, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv,
      Option.bind_eq_bind, Option.bind_some, hc, ↓reduceIte, hb]; rfl
  | bfstore p e bf sz ini =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, xv, hx, hc, bs, hb, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hc, ↓reduceIte, hb, hm]; rfl
  | vaArg x p fn =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, hw, hd, hhd, bs, hbs, m₁, hm₁, m₂, hm₂, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hw,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hhd, hbs, hm₁, hm₂]; rfl
  | vaStart p =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨gp, fp, o⟩, hva, r, hr, v, hv, hw, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hva, hr,
      hw, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | vaEnd p =>
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e₂, rfl, hA⟩
  | vaCopy d s =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, hc, bs, hbs, m₁, hm, rfl, rfl⟩ := h
    refine ⟨e₂, ?_, hA⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := d) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := s) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hw, hc,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hbs, hm]; rfl
  | farith x op p q =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, w, hw, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])),
      eval_congr hA (e := q) (fun r hr => hS r (by simp [Instr.temps, hr])), hv, hw,
      Option.bind_eq_bind, Option.bind_some]; rfl
  | fconv x p =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.instr, eval_congr hA (e := p) (fun r hr => hS r (by simp [Instr.temps, hr])), hv,
      Option.bind_eq_bind, Option.bind_some]; rfl

end Congr

/-! ### The tiles, for registers related on a set of temporaries -/

/-- A flat activation and an `Mx` activation agree on what tiles read, for
code mentioning only the temporaries in `S`. -/
structure ActOn (S : List (Nat × Sty)) (fa : Cfg.FAct) (a : Act) : Prop where
  unit : a.unit = fa.unit
  base : a.base = fa.base
  frame : a.frame = fa.fl
  regs : RegsOn S (ofFTemps fa.temps) a.regs
  slots : fa.slotAddr = Cfg.slotAddrAt fa.fl fa.base

theorem ActOn.merged {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a) :
    ActRel { fa with temps := mergeT S fa.temps a.regs } a :=
  ⟨h.unit, h.base, h.frame, mergeT_hold h.regs, h.slots⟩

theorem ActOn.withRegs {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a) {ρ : Regs}
    (hρ : RegsOn S (ofFTemps fa.temps) ρ) : ActOn S fa { a with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, hρ, h.slots⟩

section Tiles

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem} {S : List (Nat × Sty)}
  {opt : List Rules.Rule}

theorem exprTile_on {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a) {t : Sty} {e : Expr t} {v : BitVec t.width}
    (hS : ∀ p ∈ e.temps, p ∈ S) (he : fa.eval FL e = some v) (k : Nat) :
    TileOK P FL R a m (selExpr opt e k) k (width t) (toW v) :=
  exprTile opt h.merged ((eval_congr (mergeT_agree S fa.temps a.regs) hS).trans he) k

theorem selInstr_on {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a) (i : IR.Instr) (hS : ∀ p ∈ i.temps, p ∈ S)
    (hs : Rules.Legal i) {temps : FTemps} {m' : FMem} (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m'))
    (k : Nat) : ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va i k).1 = .ok (ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  obtain ⟨temps', hi', hA⟩ := instr_congr (mergeT_agree S fa.temps a.regs) hS hi
  obtain ⟨ρ', he, hh⟩ := selInstr_flat (P := P) (FL := FL) (R := R) opt h.merged i hs hi' k
  exact ⟨ρ', he, hh.regsOn_of_agree hA⟩

end Tiles

end VerifiedCC.Backend.X64.Select
