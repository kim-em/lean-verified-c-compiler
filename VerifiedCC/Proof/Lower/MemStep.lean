/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemDecomp
import VerifiedCC.Proof.Lower.MemNoEff
import VerifiedCC.Proof.Lower.ExprStepOf

/-!
# A step of the operands of a call returned in memory

While C evaluates the callee and the arguments of an unfolded call
returned in memory (`MemMRAt.op`), no `C.Red` rule fires at the call
node itself (`red_call_root`): C's reductions are inside its operands,
which stay of no effect (`rstar_callRoot`). A head of their
decomposition is then of no effect (`head_noEff`), so it is no combined
redex, no `__builtin_trap()` and no volatile access (`NoEffR.not_comb`,
`NoEffR.not_trap`, `NoEffR.not_volHead`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

/-- **No `C.Red` rule fires at a call node** whose operands are of no
effect (none is a pending store, for `pendLift`). -/
theorem red_call_root {X : C.Ctx} {fn args fty gen ty kids r' m m'} (hk : ∀ k ∈ kids, NoEffR k)
    (h : C.Red X (.op (.call fn args fty gen) ty kids) m r' m') : False := by
  cases h with
  | pendLift _ hi => cases hk _ (List.mem_of_getElem? hi)
  | vmStride hl => simp [vmStride] at hl
  | defer hl => simp [storeLhs] at hl
  | compoundRead hl => simp [compoundLhs] at hl
  | compoundHeld hl => simp [compoundLhs] at hl
  | compoundDrop hl => simp [compoundLhs] at hl

/-- A redex plugged in a node whose operands are of no effect: the node
itself, or a redex of no effect inside an operand, whose replacement by
one of no effect leaves the node's operands of no effect. -/
theorem plug_op_noEff {n ty kids r r' x'} (hk : ∀ k ∈ kids, NoEffR k) (hp : C.Plug (.op n ty kids) r r' x') :
    (r = .op n ty kids ∧ x' = r') ∨
      (NoEffR r ∧ (NoEffR r' → ∃ kids', x' = .op n ty kids' ∧ ∀ k ∈ kids', NoEffR k)) := by
  cases hp with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i k _ _ k' hi hp =>
    obtain ⟨h₁, h₂⟩ := (hk k (List.mem_of_getElem? hi)).plug hp
    refine .inr ⟨h₁, fun h => ⟨_, rfl, fun k₂ hk₂ => ?_⟩⟩
    rcases List.mem_or_eq_of_mem_set hk₂ with hk₂ | rfl
    · exact hk k₂ hk₂
    · exact h₂ h

/-- **C's reductions under a call node** whose operands are of no effect
stay in its operands, which stay of no effect. -/
theorem rstar_callRoot {L : C.Linked} {a : C.Act} {fn args fty gen ty kids x m m'} (hk : ∀ k ∈ kids, NoEffR k)
    (h : RStar L a (.op (.call fn args fty gen) ty kids) m x m') :
    ∃ kids', x = .op (.call fn args fty gen) ty kids' ∧ ∀ k ∈ kids', NoEffR k := by
  generalize he : C.RExpr.op (.call fn args fty gen) ty kids = e at h
  induction h generalizing kids with
  | refl => exact ⟨kids, he.symm, hk⟩
  | step h₁ _ ih =>
    subst he
    obtain ⟨r, r', hp, -, hr⟩ := h₁
    rcases plug_op_noEff hk hp with ⟨rfl, -⟩ | ⟨h₁, h₂⟩
    · exact (red_call_root hk hr).elim
    · obtain ⟨kids', rfl, hk'⟩ := h₂ (h₁.red hr)
      exact ih hk' rfl

/-- **The head of a decomposition under a call node** whose operands are
of no effect is the node, or of no effect. -/
theorem head_noEff {L : C.Linked} {a : C.Act} {K : C.RExpr → C.RExpr} {fn args fty gen ty kids h m m'}
    (hK : IsCtx K) (hk : ∀ k ∈ kids, NoEffR k) (hs : RStar L a (.op (.call fn args fty gen) ty kids) m (K h) m') :
    (∃ kids', h = .op (.call fn args fty gen) ty kids') ∨ NoEffR h := by
  obtain ⟨kids', he, hk'⟩ := rstar_callRoot hk hs
  have hp := hK h h
  rw [he] at hp
  rcases plug_op_noEff hk' hp with ⟨rfl, -⟩ | ⟨h₁, -⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr h₁

/-- A redex a builtin's value fills in an expression of no effect is of
no effect. -/
theorem NoEffR.plugRet {x r r' x' : C.RExpr} (hp : C.PlugRet x r r' x') (hx : NoEffR x) : NoEffR r := by
  induction hp with
  | here => exact hx
  | kid hk _ ih => cases hx with | op _ hks => exact ih (hks _ (List.mem_of_getElem? hk))
  | seqd _ ih => cases hx with | seqd _ he => exact ih he
  | pend _ _ => cases hx

theorem NoEffR.not_builtin {r : C.RExpr} (hr : NoEffR r) : r.isBuiltin = false := by
  cases hr with
  | @op n _ _ hnd _ => cases n <;> simp_all [C.RExpr.isBuiltin, NodeNE, Frontend.Slice.ExprNode.noEffect]
  | _ => rfl

/-- `rstar_callRoot`, with perhaps one more step of any redex
(`RStarB`). -/
theorem rstarB_callRoot {L : C.Linked} {a : C.Act} {fn args fty gen ty kids x m m'} (hk : ∀ k ∈ kids, NoEffR k)
    (h : RStarB L a (.op (.call fn args fty gen) ty kids) m x m') :
    ∃ kids', x = .op (.call fn args fty gen) ty kids' ∧ ∀ k ∈ kids', NoEffR k := by
  obtain ⟨x₁, m₁, hs, ⟨rfl, rfl⟩ | ⟨r, r', hp, hr⟩⟩ := h
  · exact rstar_callRoot hk hs
  obtain ⟨kids₁, rfl, hk₁⟩ := rstar_callRoot hk hs
  unfold C.PlugRed at hp
  split at hp
  · rename_i hb
    cases hp with
    | here => simp [C.RExpr.isBuiltin] at hb
    | kid hi hp' =>
      have := ((hk₁ _ (List.mem_of_getElem? hi)).plugRet hp').not_builtin
      rw [this] at hb; cases hb
  · rcases plug_op_noEff hk₁ hp with ⟨rfl, -⟩ | ⟨h₁, h₂⟩
    · exact (red_call_root hk₁ hr).elim
    · exact h₂ (h₁.red hr)

mutual
theorem NoEffR.seqEq : ∀ {e e' : C.RExpr}, SeqEq e e' → NoEffR e → NoEffR e'
  | _, _, .src, h | _, _, .val, h | _, _, .loc, h | _, _, .hole, h => h
  | _, _, .op hs, .op hnd hks => .op hnd (NoEffR.seqEqL hs hks)
  | _, _, .seqd hs, .seqd hnd he => .seqd hnd (NoEffR.seqEq hs he)
  | _, _, .pend _, h => by cases h

theorem NoEffR.seqEqL : ∀ {ks ks' : List C.RExpr}, SeqEqL ks ks' → (∀ k ∈ ks, NoEffR k) → ∀ k ∈ ks', NoEffR k
  | _, _, .nil, _ => by simp
  | _, _, .cons h hs, hks => by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact NoEffR.seqEq h (hks _ List.mem_cons_self)
    · exact NoEffR.seqEqL hs (fun k hk => hks k (List.mem_cons_of_mem _ hk)) k hk
end

/-- The match of a call returned in memory is up to `SeqEq`. -/
theorem MemMRAt.seqEq {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {e e' n code n'}
    (h : MemMRAt X G ρ m fl e n code n') (hs : SeqEq e e') : MemMRAt X G ρ m fl e' n code n' := by
  cases h with
  | src h₁ h₂ h₃ => cases hs; exact .src h₁ h₂ h₃
  | done h₁ => cases hs; exact .done h₁
  | op hcal hargs hq h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ hcf hne =>
    cases hs with
    | op hs =>
      cases hs with
      | cons hf hks =>
        exact .op (hcal.seqEq hf) (hargs.seqEq hks) (orSrc_seqEqL hq hks) h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ hcf
          (NoEffR.seqEqL (.cons hf hks) hne)

/-- **A typed head of a decomposition under a call returned in memory** is
of no effect: the call node itself is refused by `TRAt`
(`trAt_call_notComp`). -/
theorem head_noEff_mem {L : C.Linked} {a : C.Act} {K : C.RExpr → C.RExpr} {fn args fty gen ty kids h m m'}
    {Y : Typed.Ctx} {fl vo : Bool} {T cs es}
    (hK : IsCtx K) (hk : ∀ k ∈ kids, NoEffR k) (hs : RStar L a (.op (.call fn args fty gen) ty kids) m (K h) m')
    (hrm : C.retInMem T cs es fty.ret.ty = true) (ht : TRAt Y fl false vo h) : NoEffR h := by
  rcases head_noEff hK hk hs with ⟨kids', rfl⟩ | hn
  · obtain ⟨c, hc⟩ := C.comp_of_retInMem hrm
    exact (trAt_call_notComp ht (C.Plug.here (r' := .val .undef [])) c hc).elim
  · exact hn

theorem NoEffR.not_comb {h : C.RExpr} (hn : NoEffR h) : ¬CombinedHead h := by
  cases hn with
  | @op n _ _ hnd _ => cases n <;> simp_all [CombinedHead, NodeNE, Frontend.Slice.ExprNode.noEffect]
  | _ => simp [CombinedHead]

theorem NoEffR.not_trap {ty nm fe} (hn : NoEffR (.op (.builtin .trap ⟨[]⟩ nm fe) ty [])) : False := by
  cases hn with
  | op hnd _ => simp [NodeNE, Frontend.Slice.ExprNode.noEffect] at hnd

theorem NoEffR.not_volHead {h : C.RExpr} {c : List St} (hn : NoEffR h) : ¬VolHead h c := by
  rintro ⟨i, -, -, ⟨e, cf, fe, rp, ty, kid, rfl, hv, -⟩ | ⟨lv, rv, ty, kl, kr, rfl, -⟩⟩
  · cases hn with
    | op hnd _ => simp [NodeNE, Frontend.Slice.ExprNode.noEffect, hv] at hnd
  · cases hn with
    | op hnd _ => simp [NodeNE, Frontend.Slice.ExprNode.noEffect] at hnd

/-- **The operands of a call returned in memory** in mid-evaluation are
typed (`MemRAt.callOp`; the node itself is refused by `TRAt`, and is no
stage of a statement expression) and of `GR`, at any `mem`. -/
theorem InvM.memOp {fl vo mem : Bool} {ps : List Program} [Profiles ps] {fn args fty gen ty kids c k a stk m}
    {T cs es} (hrm : C.retInMem T cs es fty.ret.ty = true)
    (hinv : InvM fl vo mem ps (.expr (.op (.call fn args fty gen) ty kids) c k a stk m)) :
    ∃ P, ps[a.unit]? = some P ∧ (∀ x ∈ kids, TRAt (actY P a) fl false vo x) ∧ ∀ x ∈ kids, GR (srcL ps) a x := by
  obtain ⟨q, hq⟩ := C.comp_of_retInMem hrm
  have hnt : ∀ {Y : Typed.Ctx} {vl}, ¬TRAt Y fl vl vo (.op (.call fn args fty gen) ty kids) := fun ht =>
    trAt_call_notComp ht (C.Plug.here (r' := .val .undef [])) q hq
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  have hgr : GR (srcL ps) a (.op (.call fn args fty gen) ty kids) := by
    rcases hg with hg | ⟨_, E, body, hp, _⟩
    · exact hg
    · cases hp
  have hse : ¬SETAt ps fl false vo mem (.op (.call fn args fty gen) ty kids) c k a := by
    rintro ⟨-, _, -, -, ⟨E, body, hp, -⟩ | hp⟩ <;> cases hp
  have hty := hinv.typed.1
  cases mem with
  | false =>
    rcases hty with ⟨_, _, ht, _⟩ | h
    · exact (hnt ht).elim
    · exact (hse h).elim
  | true =>
    rcases hty with ⟨_, _, ht, _⟩ | h | ⟨-, P, hP, -, hmr⟩
    · exact (hnt ht).elim
    · exact (hse h).elim
    · cases hmr with
      | callOp _ hk => exact ⟨P, hP, hk, fun x hx => gr_kid hgr hx⟩
      | tr ht _ => exact (hnt ht).elim

end VerifiedCC.Proof.Lower
