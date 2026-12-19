/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Temps

/-!
# Argument lists: calls and edges

`selArgs_ok`: the tile of a list of expressions runs, where the flat
semantics evaluates them, to registers holding their values (`ArgsHold`);
the values cross the boundary as the flat semantics' ABI values
(`abiArgs_eq`). `assignParams_rev` and `RegsOn.seqSet`: an `Mx` edge's
simultaneous assignment of block parameters is the flat semantics'
`FTemps.setAll`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-- Argument registers holding flat values, at their types' widths and
of their types' classes (INTEGER only: `funcFltFree`). -/
def ArgsHold (ρ : Regs) : List Mx.Arg → List FVal → Prop
  | [], [] => True
  | r :: rs, v :: vs => r.w = width v.1 ∧ (r.flt = v.1.isFlt ∧ v.1.isFlt = false) ∧ low (width v.1) (ρ r.reg) = toW v.2 ∧
      ArgsHold ρ rs vs
  | _, _ => False

theorem ArgsHold.stable {ρ ρ' : Regs} {k k' : Nat} (hf : Frame k k' ρ ρ') :
    ∀ {rs : List Mx.Arg} {vs : List FVal}, (∀ r ∈ rs, ResOK k (.reg r.reg)) → ArgsHold ρ rs vs → ArgsHold ρ' rs vs
  | [], [], _, _ => trivial
  | r :: rs, v :: vs, hr, ⟨h1, h0, h2, h3⟩ => by
      refine ⟨h1, h0, ?_, ArgsHold.stable hf (fun r' h' => hr r' (List.mem_cons_of_mem _ h')) h3⟩
      have := (hr r (List.mem_cons_self ..)).stable hf
      simp only [opVal] at this
      rw [this]; exact h2
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

/-- The widths and classes of argument registers holding flat values are
their types'. -/
theorem ArgsHold.classes {ρ : Regs} : ∀ {rs : List Mx.Arg} {vs : List FVal}, ArgsHold ρ rs vs →
    rs.map (fun a => (a.w.n, a.flt)) = vs.map (fun v => ((width v.1).n, v.1.isFlt))
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, ⟨hfl, _⟩, _, h3⟩ => by
      simp only [List.map_cons, h1, hfl, ArgsHold.classes h3]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem abi_eq {t : Sty} (hf : t.isFlt = false) (y : BitVec 64) (x : BitVec t.width)
    (h : low (width t) y = toW x) : (C.AbiVal.mk (width t).n (low (width t) y)) = Cfg.FVal.abi ⟨t, x⟩ := by
  cases t with
  | flt => cases hf
  | _ => simp only [Cfg.FVal.abi, h] <;> rfl

theorem abiArgs_eq {ρ : Regs} : ∀ {rs : List Mx.Arg} {vs : List FVal}, ArgsHold ρ rs vs →
    abiArgs ρ rs = vs.map Cfg.FVal.abi
  | [], [], _ => rfl
  | ⟨w, sg, reg, fl⟩ :: rs, ⟨t, x⟩ :: vs, ⟨h1, ⟨hfl, h0⟩, h2, h3⟩ => by
      simp only at h1 hfl; subst h1 hfl
      simp only [abiArgs, List.map_cons, abiOf, h0, Bool.false_eq_true, ↓reduceIte] at abiArgs_eq ⊢
      rw [abi_eq h0 _ _ h2]
      exact congrArg _ (abiArgs_eq h3)
  | [], _ :: _, h | _ :: _, [], h => h.elim

section

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem} {S : List (Nat × Sty)}
  {opt : List Rules.Rule}

theorem selArgs_ok {fa : Cfg.FAct} :
    ∀ (es : List AExpr) {a : Act} (k : Nat) {vs : List FVal}, ActOn S fa a →
      (∀ p ∈ es.flatMap (·.2.temps), p ∈ S) → es.all aexprFltFree = true → fa.evalList FL es = some vs →
      ∃ ρ', execs P FL R a m (selArgs (ET opt) es k).1 = .ok (ρ', m) ∧
        Frame k (selArgs (ET opt) es k).2.2 a.regs ρ' ∧
        k ≤ (selArgs (ET opt) es k).2.2 ∧ ArgsHold ρ' (selArgs (ET opt) es k).2.1 vs ∧
        ∀ r ∈ (selArgs (ET opt) es k).2.1, ResOK (selArgs (ET opt) es k).2.2 (.reg r.reg)
  | [], a, k, vs, _, _, _, hv => by
      simp only [Cfg.FAct.evalList, Expr.fevalList, Option.some.injEq] at hv; subst hv
      exact ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, trivial, by simp [selArgs]⟩
  | ⟨t, e⟩ :: es, a, k, vs, h, hS, hF, hv => by
      simp only [List.all_cons, aexprFltFree, Bool.and_eq_true, Bool.not_eq_true'] at hF
      simp only [Cfg.FAct.evalList, Expr.fevalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hv
      obtain ⟨v, hv, vs', hvs, rfl⟩ := hv
      have h1 : ∀ p ∈ e.temps, p ∈ S := fun p hp => hS p (by simp [hp])
      have h2 : ∀ p ∈ es.flatMap (·.2.temps), p ∈ S := fun p hp =>
        hS p (by simp only [List.flatMap_cons]; exact List.mem_append_right _ hp)
      have ha := toReg_ok (exprTile_on (P := P) (R := R) (m := m) (opt := opt) h h1 hv k)
      change TileOK _ _ _ _ _ (toRegT (ET opt t e k)) _ _ _ at ha
      obtain ⟨⟨ie, r, k₁⟩, ht⟩ : ∃ x, toReg (ET opt t e k) = x := ⟨_, rfl⟩
      simp only [toRegT, ht] at ha
      obtain ⟨ρ₁, he₁, hval, hf₁, hr₁, hk₁⟩ := ha
      obtain ⟨ρ₂, he₂, hf₂, hk₂, hh₂, hr₂⟩ :=
        selArgs_ok es (a := { a with regs := ρ₁ }) k₁ (h.withRegs (h.regs.frame hf₁)) h2 hF.2 hvs
      obtain ⟨⟨is, rs, k₂⟩, hs⟩ : ∃ x, selArgs (ET opt) es k₁ = x := ⟨_, rfl⟩
      rw [hs] at he₂ hf₂ hk₂ hh₂ hr₂
      simp only at he₁ hval hf₁ hr₁ hk₁ he₂ hf₂ hk₂ hh₂ hr₂
      simp only [selArgs, ht, hs]
      refine ⟨ρ₂, by rw [execs_append he₁]; exact he₂, hf₁.trans hf₂ hk₁ hk₂, by omega, ⟨rfl, ⟨rfl, hF.1.1⟩, ?_, hh₂⟩, ?_⟩
      · have := hr₁.stable hf₂
        simp only [opVal] at this hval
        rw [this]; exact hval
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hr₁.mono hk₂
        · exact hr₂ r' hr'

end

/-- Arguments that are temporaries have no code. -/
theorem selArgs_temps (opt : List Rules.Rule) : ∀ (es : List AExpr) (k : Nat), es.all isTempArg = true →
    (selArgs (ET opt) es k).1 = [] ∧ (selArgs (ET opt) es k).2.2 = k
  | [], _, _ => ⟨rfl, rfl⟩
  | ⟨t, e⟩ :: es, k, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases e <;> simp only [isTempArg] at h <;> try exact absurd h.1 (by decide)
      have := selArgs_temps opt es k h.2
      simp only [selArgs, ET, selExpr_temp, toReg]
      exact this

/-! ### Simultaneous assignment -/

/-- Set registers in order (a later duplicate wins). -/
def seqSet (ρ : Regs) : List VReg → List (BitVec 64) → Regs
  | p :: ps, v :: vs => seqSet (ρ.set p v) ps vs
  | _, _ => ρ

theorem assignParams_snoc (ρ : Regs) (p : VReg) (v : BitVec 64) :
    ∀ (ps : List VReg) (vs : List (BitVec 64)), ps.length = vs.length →
      assignParams ρ (ps ++ [p]) (vs ++ [v]) = assignParams (ρ.set p v) ps vs
  | [], [], _ => rfl
  | q :: ps, w :: vs, h => by
      simp only [List.cons_append, assignParams]
      rw [assignParams_snoc ρ p v ps vs (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem assignParams_rev : ∀ (ρ : Regs) (ps : List VReg) (vs : List (BitVec 64)), ps.length = vs.length →
    assignParams ρ ps.reverse vs.reverse = seqSet ρ ps vs
  | _, [], [], _ => rfl
  | ρ, p :: ps, v :: vs, h => by
      simp only [List.reverse_cons, seqSet]
      rw [assignParams_snoc ρ p v _ _ (by simpa using h), assignParams_rev _ ps vs (by simpa using h)]
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h

/-- Values in 64-bit registers holding flat values in their low bits. -/
def ValsHold : List (BitVec 64) → List FVal → Prop
  | [], [] => True
  | y :: ys, v :: vs => low (width v.1) y = toW v.2 ∧ ValsHold ys vs
  | _, _ => False

theorem ArgsHold.vals {ρ : Regs} : ∀ {rs : List Mx.Arg} {vs : List FVal}, ArgsHold ρ rs vs →
    ValsHold (rs.map (ρ ·.reg)) vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨_, _, h2, h3⟩ => ⟨h2, ArgsHold.vals h3⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem RegsOn.setAllRegs {S : List (Nat × Sty)} :
    ∀ (ps : List ATemp) {env env' : FTemps} {σ : Regs} {ys : List (BitVec 64)} {vs : List FVal},
      RegsOn S (ofFTemps env) σ → ValsHold ys vs → env.setAll ps vs = some env' →
      RegsOn S (ofFTemps env') (seqSet σ (ps.map fun p => tempReg p.2) ys) := by
  intro ps
  induction ps with
  | nil =>
      intro env env' σ ys vs h hv he
      cases vs with
      | nil => simp only [FTemps.setAll, Option.some.injEq] at he; subst he; cases ys <;> exact h
      | cons => simp [FTemps.setAll] at he
  | cons p ps ih =>
      intro env env' σ ys vs h hv he
      obtain ⟨t, x⟩ := p
      cases vs with
      | nil => simp [FTemps.setAll] at he
      | cons v vs =>
        obtain ⟨t', v⟩ := v
        cases ys with
        | nil => exact hv.elim
        | cons y ys =>
          obtain ⟨hy, hys⟩ := hv
          simp only [FTemps.setAll] at he
          split at he
          · rename_i heq
            subst heq
            exact ih (h.setFull x v y hy) hys he
          · cases he

theorem setAll_length : ∀ {env env' : FTemps} {ps : List ATemp} {vs : List FVal}, env.setAll ps vs = some env' →
    ps.length = vs.length
  | _, _, [], [], _ => rfl
  | env, _, ⟨t, x⟩ :: ps, ⟨t', v⟩ :: vs, h => by
      simp only [FTemps.setAll] at h
      split at h
      · simpa using setAll_length h
      · cases h
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [FTemps.setAll] at h

theorem ValsHold.length : ∀ {ys : List (BitVec 64)} {vs : List FVal}, ValsHold ys vs → ys.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [ValsHold.length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

end VerifiedCC.Backend.X64.Select
