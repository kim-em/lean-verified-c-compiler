/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-!
# Reach rules: the VCG's expression engines

`exec_CS`, `exec_retCS` (`CondEval.lean`), `exec_cmpIncV` and
`exec_iteIncV` (`IncCmpV.lean`) for `Reach` under an invariant `I` kept by
the changes of memory that keep the protected blocks `K`, by
`reach_exprInv` with the engines' own step lemmas (from the nauty lead's
port, in this library's conventions), and the frame rule `vcg_iteInc`'s
twin `reach_vcg_iteInc`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {c : ExprCont} {k : Cont} {stk : List Frame}

/-- **An expression of `CS` evaluates silently to its value** (`exec_CS`),
in the same memory. -/
theorem reach_CS (hIK : IKeep I K) (hc : NotAsm c) {z : Int} {r : RExpr} (h : CS ⟨L, a⟩ m z r)
    (hI : I (.expr r c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int z) fp) c k a stk m, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int z) fp) c k a stk m, log)) :
    Reach (openLTS L E) I W Q (.expr r c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr r c k a stk m) rfl (fun r M => M = m ∧ CS ⟨L, a⟩ m z r) μ ?_ ?_ ?_ hI ?_
    r m ⟨rfl, h⟩
  · rintro r M ⟨rfl, -⟩; exact Kept.refl _
  · rintro r M ⟨rfl, h⟩ hd
    obtain ⟨r₀, x, r', hpl, hb, hr⟩ := h.progress hd
    exact step_of_red (not_exprConflict_of_reads h.reads) hb hpl hr
  · rintro r M ⟨rfl, h⟩ hd l s hs
    obtain ⟨hl, r₀, x, r', m', hpl, hr, rfl⟩ :=
      step_inert h.inert h.inertRet (not_exprConflict_of_reads h.reads) hd hc hs
    obtain ⟨rfl, h', hlt⟩ := h.step hpl hr
    exact ⟨hl, r', _, rfl, ⟨rfl, h'⟩, hlt⟩
  · rintro r M ⟨rfl, h⟩ hd hI'
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨rfl, -⟩ := h.done hfp
    exact hk fp hI'

/-- **`return e`** of an expression of `CS` (`exec_retCS`). -/
theorem reach_retCS (hIK : IKeep I K) {e : Ast.Expr} {z : Int} (h : CS ⟨L, a⟩ m z (.src e))
    (hI : I (.stmt (.ret (some e)) k a stk m, log))
    (hk : I (.ret (.int z) k a stk m, log) → Reach (openLTS L E) I W Q (.ret (.int z) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some e)) k a stk m, log) :=
  Only.reachSame hIK only_retSome rfl rfl hI fun hI₀ =>
    reach_CS hIK notAsm_ret h hI₀ fun _ hI₁ => Only.reachSame hIK only_retV rfl rfl hI₁ hk
end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : ICS}

/-- **`I op R` evaluates silently** (`exec_cmpIncV`), `I`'s store into a
block not protected. -/
theorem reach_cmpIncV (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K S.bx) (hI : I (.expr (.src S.E) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (S.z L.target)) fp) ec k a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (S.z L.target)) fp) ec k a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.E) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.E) ec k a stk m) rfl (CF L a m S) (cfW S.lv S.R) ?_ ?_ ?_ hI ?_
    _ _ .src
  · intro r M h
    rcases h.inM with rfl | rfl
    · exact Kept.refl _
    · exact Kept.storeMem hK _ _
  · intro r M h hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r M h hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', M', rfl, h', hw'⟩
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **`if (I op R) t else e`** (`exec_iteIncV`), `I`'s store into a block
not protected. -/
theorem reach_iteIncV (hIK : IKeep I K) (hS : S.OK L a m) {t e : Stmt} {k : Cont} {stk : List Frame}
    (hK : ¬ K S.bx) (hI : I (.stmt (.ite S.E t e) k a stk m, log))
    (ht : S.z L.target ≠ 0 → I (.stmt t k a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt t k a stk (S.mS L.target m), log))
    (he : S.z L.target = 0 → I (.stmt e k a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt e k a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite S.E t e) k a stk m, log) := by
  refine Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpIncV hIK hS notAsm_ite hK hI₀ fun fp hI₁ => ?_
  refine Only.reachSame hIK only_iteV rfl rfl hI₁ fun hI₂ => ?_
  by_cases hx : S.z L.target = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI₂ ⊢; exact he hx hI₂
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI₂ ⊢; exact ht hx hI₂
end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (x' op R) t else e`** for an integer slot `x`, where `x'` is
`++x`, `--x`, `x++` or `x--` (`pre`, `inc`; `vcg_iteInc`). The comparison
uses the new value for a prefix operator and the old one for a postfix
one (C17 6.5.2.4p2-3 for postfix, 6.5.3.1p2-3 for prefix); either branch starts from the memory with the
updated `x`. -/
theorem reach_vcg_iteInc (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n r') M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n r' = v') {tS eS : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
      tyI catI locI) R fe') ty cat loc) tS eS) k A stk M, log))
    (ht : cmpRes o (if pre then r' else z) y ≠ 0 → ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt tS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt tS k A stk M', log))
    (he : cmpRes o (if pre then r' else z) y = 0 → ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt eS k A stk M', log) → Reach (openLTS L E) I W Q (.stmt eS k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
      tyI catI locI) R fe') ty cat loc) tS eS) k A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  let J : ICS := ICS.mk (.mk (.var (.local s.x)) t .lvalue l) pre inc kd ct fe tyI catI locI o kcm R fe' ty cat loc
    s.b n sg al z r kl y
  have hS : J.OK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_iteIncV (S := J) hIK hS hnk hI (fun hz => ht hz _ hF' (keptOut_storeMem _ _ _ _)) (fun hz => he hz _ hF' (keptOut_storeMem _ _ _ _))
end

attribute [c_stmt] reach_vcg_iteInc reach_retCS

end VerifiedCC.Logic.VCG
