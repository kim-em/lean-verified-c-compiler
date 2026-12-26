/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StepParts
import VerifiedCC.Proof.Lower.InvStep
import VerifiedCC.Proof.Lower.SEMatch
import VerifiedCC.Proof.Lower.SEDecomp

/-!
# Full-expression steps: conditions

The steps of the target from a full expression whose operand code has
run, toward `StepPartsAt.ready` and `StepPartsAt.dec`:

* `ready_step`: a condition whose truth value is ready (`FullMAt`'s
  third case). For `if`, the lowered `ite` is C's `iteV`. For the
  condition of `while`, `do` and `for`, the lowered test's `ite`
  branches, and C waits with its value (`DecRAt`).
* `dec_step`: a decided loop condition (C17 6.8.5p4). When the
  condition of `while` or `for` is true, entering the body's `block` is
  C's `whileV` or `forV` into the body; when that of `do` is true, the
  lowered `loop` restarts the loop (`skipLoop`), as C's `doV` does
  (6.8.5.2p1), the body running next. When false, the `exit 0` out of the loop is C's step to
  the end of the loop.

The step of a `for` (`forStep`) is no condition: `done_forStep` takes
it (`StepPartsProof.lean`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-! ### Helpers -/

/-- The typing of a full expression in mid-evaluation that the expression
match relates (`MRAt`), at any `mem`: typed (`TRAt`), or of a statement
expression at statement position. At `mem := true` a memory statement's
stage (`MemETAt`) that the match relates is typed (`MRAt.memR_tr`). -/
theorem InvAt.exprTyped {am : Bool} {fl : Bool} {vo mem : Bool} {ps : List Program} [Profiles ps] {e c k a stk m}
    {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m₀ : C.Mem} {fl' : Bool} {n code r n'}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m)) (hm : MRAt X G ρ m₀ fl' e n code r n') :
    (∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ e) ∨
      (∃ E body, Progress.SEPre E e ∧ Frontend.Stmt.voidStmtExpr? (.expr E) = some body) ∨ SEPost e := by
  cases mem with
  | false =>
    rcases hinv.typed.1 with ⟨P, hP, ht, _⟩ | ⟨_, _, _, _, ⟨E, body, hp, hv, _⟩ | hp⟩
    · exact .inl ⟨P, hP, ht⟩
    · exact .inr (.inl ⟨E, body, hp, hv⟩)
    · exact .inr (.inr hp)
  | true =>
    rcases hinv.typed.1 with ⟨P, hP, ht, _⟩ | ⟨_, _, _, _, ⟨E, body, hp, hv, _⟩ | hp⟩ | ⟨_, P, hP, _, hmr⟩
    · exact .inl ⟨P, hP, ht⟩
    · exact .inr (.inl ⟨E, body, hp, hv⟩)
    · exact .inr (.inr hp)
    · exact .inl ⟨P, hP, hm.memR_tr hmr⟩

/-- C catches up on a full expression in mid-evaluation whose matched
lowered code has run: by `MRAt.catchUp`, or, for the postlude of a
statement expression at statement position, by `sePost_cu` (its prelude
matches no lowered code, `not_MR_sePre`). -/
theorem InvAt.cu {am : Bool} {fl : Bool} {vo mem : Bool} {ps : List Program} [Profiles ps] {e c k a stk m}
    {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n r n'}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m)) (hA : AtomR X G (srcL ps) a)
    (hm : MRAt X G ρ m fl e n [] r n') : CU (srcL ps) a G ρ e m r := by
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  rcases hinv.exprTyped hm with ⟨_, hP', ht⟩ | ⟨E, body, hp, hv⟩ | hp
  · rcases hg with hg | ⟨_, E, body, hp, hv, _⟩
    · exact MRAt.catchUp hA (hA.enums.symm.trans (CStep.enums_of_unit (L := srcL ps) hP')) hm rfl hg ht
    · exact (not_MR_sePre hp hv hm).elim
  · exact (not_MR_sePre hp hv hm).elim
  · exact sePost_cu hp hm rfl

/-- A full expression in mid-evaluation whose matched lowered code starts
with a call is neither in the prelude (`not_MR_sePre`) nor in the
postlude (whose code is at most the setting of its value) of a
statement expression at statement position: it has the invariants of
an ordinary full expression. -/
theorem InvAt.gr_exprT {am : Bool} {vo mem : Bool} {fl : Bool} {ps : List Program} [Profiles ps] {e c k a stk m}
    {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m₀ n r n' dst f sig args rest}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m))
    (hm : MRAt X G ρ m₀ fl e n (.instr (.call dst f sig args) :: rest) r n') :
    Progress.GR (srcL ps) a e ∧ ∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ e := by
  have hpost : ¬ SEPost e := by
    intro hp
    generalize hcd : (Lc.Stmt.instr (.call dst f sig args) :: rest) = code at hm
    cases hp <;> cases hm
    all_goals try simp_all
    all_goals (rename_i hk; cases hk <;> simp_all)
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  rcases hinv.exprTyped hm with ht | ⟨E, body, hp, hv⟩ | hp
  · rcases hg with hg | ⟨_, E, body, hp, hv, _⟩
    · exact ⟨hg, ht⟩
    · exact (not_MR_sePre hp hv hm).elim
  · exact (not_MR_sePre hp hv hm).elim
  · exact (hpost hp).elim

/-- The decomposition of the lowered code matched by a full expression in
mid-evaluation: by `MRAt.decomp`, or, for the postlude of a statement
expression at statement position, by `sePost_decomp` (its prelude
matches no lowered code, `not_MR_sePre`). -/
theorem InvAt.decomp {am : Bool} {fl : Bool} {vo mem : Bool} {ps : List Program} [Profiles ps] {e c k a stk m P}
    {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n code r n'}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m)) (hA : AtomR X G (srcL ps) a) (hP : ps[a.unit]? = some P)
    (hm : MRAt X G ρ m fl e n code r n') (hc : code ≠ [])
    -- atom: generalised by A5-4b (`ham`, as `MRAt.decomp`)
    (ham : am = false) :
    DecompAt (srcL ps) a X G (actY P a) ρ m ⟨fl, vo, false, am, mem⟩ e n code (MRPAt X G fl n r n') := by
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  have hE : X.P.enums = (actY P a).P.enums := by rw [← hA.enums, CStep.enums_of_unit (L := srcL ps) hP]; rfl
  rcases hinv.exprTyped hm with ⟨P', hP', ht⟩ | ⟨E, body, hp, hv⟩ | hp
  · rw [hP] at hP'; cases hP'
    rcases hg with hg | ⟨_, E, body, hp, hv, _⟩
    · exact MRAt.decomp hA hE ham hm hc hg ht
    · exact (not_MR_sePre hp hv hm).elim
  · exact (not_MR_sePre hp hv hm).elim
  · exact sePost_decomp hp hm hc

theorem truth_memEqC {mC mL : C.Mem} (h : MemEq mC mL) (v : C.Val) : C.truth mC v = C.truth mL v := by
  rw [← h]; cases v <;> rfl

theorem cstep_plusD {L : C.Linked} {E : C.EnvSpec} {log : List C.Event} {s s' : C.State}
    (h : C.Step L E log s none s') : Plus (C.openLTS L E) (s, log) [] (s', log) := by
  simpa using Plus.step (L := C.openLTS L E) (l := none) (s' := (s', log))
    (show (C.openLTS L E).step (s, log) none (s', log) from ⟨h, by simp⟩) (.refl _)

theorem condR_detD {fl : Bool} {r n cc cv n₁ cc' cv' n₁'} (h : CondRAt fl r n cc cv n₁) (h' : CondRAt fl r n cc' cv' n₁') :
    cc = cc' ∧ cv = cv' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- The first statement of a non-stuttering state is the head of its
code. -/
theorem cfg_consD {S : St} {K : Lc.Cont} {x : St} {rest : List St} (h : (cfg S K).1 = x :: rest)
    (hn : NoStutter S K) : S = x ∧ (kflat K).1 = rest := by
  cases S with
  | skip =>
    cases K with
    | seq s k' => exact absurd (.inr ⟨rfl, s, k', rfl⟩) hn
    | _ => simp [cfg, kflat, flatS] at h
  | seq a b => exact absurd (.inl ⟨a, b, rfl⟩) hn
  | _ =>
    simp only [cfg, flatS, List.singleton_append, List.cons.injEq] at h
    exact ⟨h.1, h.2⟩

theorem cfg_eqD {S : St} {K : Lc.Cont} {L : List St} {B : Lc.Cont} (h₁ : (kflat K).1 = L) (h₂ : (kflat K).2 = B) :
    cfg S K = (flatS S ++ L, B) := by
  simp only [cfg, h₁, h₂]

/-- A non-stuttering state with no code before its boundary is at
`skip` before it. -/
theorem cfg_nilD {S : St} {K : Lc.Cont} (h : (cfg S K).1 = []) (hn : NoStutter S K) : S = .skip ∧ K = (cfg S K).2 := by
  cases S with
  | skip =>
    cases K with
    | seq s k' => exact absurd (.inr ⟨rfl, s, k', rfl⟩) hn
    | _ => exact ⟨rfl, by simp [cfg, kflat]⟩
  | seq a b => exact absurd (.inl ⟨a, b, rfl⟩) hn
  | _ => simp [cfg, flatS] at h

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- A silent prefix keeps what a target step reaches. -/
theorem reach_preD {i : Nat} {s s₁ : C.State × List C.Event} {l t'}
    (h : Star (C.openLTS (srcL ps) E) s [] s₁) (hr : ReachAt fl (exprMatchAt fl us) ps us E i s₁ l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i s l t' := by
  rcases hr with ⟨s₂, h₂, hb⟩ | ⟨i', s', hp | ⟨hp, hi⟩, hr⟩
  · exact .inl ⟨s₂, by simpa using h.trans h₂, hb⟩
  · exact .inr ⟨i', s', .inl (by simpa using h.trans_plus hp), hr⟩
  · exact .inr ⟨i', s', .inr ⟨by simpa using h.trans hp, hi⟩, hr⟩

theorem stepOut_preD {i : Nat} {e₀ e c k a stk m S K a' stk' m' l t'}
    (h : Star (C.openLTS (srcL ps) E) (.expr e₀ c k a stk m, log) [] (.expr e c k a stk m, log))
    (hr : StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t') :
    StepOutAt fl ps us E i e₀ c k a stk m log S K a' stk' m' l t' := by
  rcases hr with hr | ⟨s₁, h₁, hms, hst⟩
  · exact .inl (reach_preD h hr)
  · exact .inr ⟨s₁, by simpa using h.trans h₁, hms, hst⟩

/-- C branches on a value of no truth value: undefined. -/
theorem reach_condUBD {i : Nat} {v : C.Val} {fp c k a stk m l t'} (hc : IsCond c) (ht : C.truth m v = none) :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr (.val v fp) c k a stk m, log) l t' := by
  refine .inl ⟨(.wrong, log), (cstep_plusD (.condUB ?_ ht)).star, .inl trivial⟩
  cases c <;> simp only [IsCond] at hc
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))

/-! ### A condition whose truth value is ready -/

/-- **A ready condition**: `if` branches as C does; the test of `while`,
`do` or `for` branches and C waits, decided (`DecRAt`). -/
theorem ready_step {i S K a' stk' m' v fp c k a stk m l t' P X r n cc cv n₁}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c)
    (hns : NoStutter S K) (hr : Ready (a'.ctx us) a'.temps m v cv) (hc : CondRAt fl r n cc cv n₁) (hcond : IsCond c)
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k (some r) n (cc ++ (cfg S K).1) (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr (.val v fp) c k a stk m, log) l t' := by
  obtain ⟨z, b', hz, htz, hw⟩ := hr
  generalize hT : cc ++ (cfg S K).1 = tl at hf
  generalize hB : (cfg S K).2 = B at hf
  generalize hro : (some r : Option AExpr) = ro at hf
  cases hf with
  | discard | forStep | ret | init | switchCond => simp [IsCond] at hcond
  | @doCond _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hl hc' hk =>
    cases hro
    obtain ⟨rfl, rfl⟩ := condR_detD hc hc'
    obtain ⟨w, sg, ce⟩ := cv
    have h₁ := List.append_cancel_left hT
    simp only [testIte] at h₁
    obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
    have hm₀ := hx.meas
    cases hst with
    | ite he ht =>
      rw [hz] at he; cases he
      rw [← truth_memEqC hx.mem, htz] at ht; cases ht
      refine .inr ⟨meas (if b' then .skip else .exit 0) K, _, .inr ⟨.refl _, ?_⟩, .inl ?_⟩
      · cases b' <;> simp only [meas, stSize, ite_true, ite_false, Bool.false_eq_true] at hm₀ ⊢ <;> omega
      refine .expr hx.act hx.ctx hx.vars (.inl ⟨.inr (.inl ⟨v, fp, b', rfl, hw, ?_⟩), hx.mem⟩) (Nat.le_refl _) hx.stk hx.dst hx.retRes
      have hd := DecRAt.doCond (t := b') hb hl hc' hk
      have hc₁ : ∀ S', (cfg S' K).1 = flatS S' := fun S' => by simp only [cfg, hK, List.append_nil]
      have hc₂ : ∀ S', (cfg S' K).2 = (cfg (.ite ce .skip (.exit 0)) K).2 := fun _ => rfl
      rw [hc₁, hc₂, hB]
      cases b' <;> exact hd
    | iteUB hall =>
      have := hall _ hz
      rw [← truth_memEqC hx.mem, htz] at this; cases this
  | @forCond _ _ _ _ _ _ _ _ _ _ _ _ bb _ st _ _ fi hl hc' hb hs hk =>
    cases hro
    obtain ⟨rfl, rfl⟩ := condR_detD hc hc'
    obtain ⟨w, sg, ce⟩ := cv
    have h₁ := List.append_cancel_left (hT.trans (List.append_assoc _ _ _))
    simp only [testIte, List.cons_append, List.nil_append] at h₁
    obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
    have hm₀ := hx.meas
    cases hst with
    | ite he ht =>
      rw [hz] at he; cases he
      rw [← truth_memEqC hx.mem, htz] at ht; cases ht
      refine .inr ⟨meas (if b' then .skip else .exit 0) K, _, .inr ⟨.refl _, ?_⟩, .inl ?_⟩
      · cases b' <;> simp only [meas, stSize, ite_true, ite_false, Bool.false_eq_true] at hm₀ ⊢ <;> omega
      refine .expr hx.act hx.ctx hx.vars (.inl ⟨.inr (.inl ⟨v, fp, b', rfl, hw, ?_⟩), hx.mem⟩) (Nat.le_refl _) hx.stk hx.dst hx.retRes
      have hd := DecRAt.forCond (t := b') (fi := fi) hl hc' hb hs hk
      have hc₁ : ∀ S', (cfg S' K).1 = flatS S' ++ (.block bb :: flatS st) := fun S' => by simp only [cfg, hK]
      have hc₂ : ∀ S', (cfg S' K).2 = (cfg (.ite ce .skip (.exit 0)) K).2 := fun _ => rfl
      rw [hc₁, hc₂, hB]
      cases b' <;> simpa [flatS] using hd
    | iteUB hall =>
      have := hall _ hz
      rw [← truth_memEqC hx.mem, htz] at this; cases this
  | ite hc' hst' hse hk =>
    cases hro
    obtain ⟨rfl, rfl⟩ := condR_detD hc hc'
    obtain ⟨w, sg, ce⟩ := cv
    have h₁ := List.append_cancel_left (hT.trans (List.append_assoc _ _ _))
    simp only [List.singleton_append] at h₁
    obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
    cases hst with
    | ite he ht =>
      rw [hz] at he; cases he
      rw [← truth_memEqC hx.mem, htz] at ht; cases ht
      exact .inr ⟨_, _, .inl (cstep_plusD (.iteV hw)), .inl (.stmt hx.act hx.ctx hx.vars
        (by cases b' <;> first | exact .run hse hk (cfg_eqD hK hB) hx.mem | exact .run hst' hk (cfg_eqD hK hB) hx.mem)
        (Nat.le_refl _) hx.stk hx.dst)⟩
    | iteUB hall =>
      have := hall _ hz
      rw [← truth_memEqC hx.mem, htz] at this; cases this
  | @whileCond _ _ _ _ _ _ _ _ _ _ _ bb _ _ hl hc' hb hk =>
    cases hro
    obtain ⟨rfl, rfl⟩ := condR_detD hc hc'
    obtain ⟨w, sg, ce⟩ := cv
    have h₁ := List.append_cancel_left hT
    simp only [testIte] at h₁
    obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
    have hm₀ := hx.meas
    cases hst with
    | ite he ht =>
      rw [hz] at he; cases he
      rw [← truth_memEqC hx.mem, htz] at ht; cases ht
      refine .inr ⟨meas (if b' then .skip else .exit 0) K, _, .inr ⟨.refl _, ?_⟩, .inl ?_⟩
      · cases b' <;> simp only [meas, stSize, ite_true, ite_false, Bool.false_eq_true] at hm₀ ⊢ <;> omega
      refine .expr hx.act hx.ctx hx.vars (.inl ⟨.inr (.inl ⟨v, fp, b', rfl, hw, ?_⟩), hx.mem⟩) (Nat.le_refl _) hx.stk hx.dst hx.retRes
      have hd := DecRAt.whileCond (t := b') hl hc' hb hk
      have hc₁ : ∀ S', (cfg S' K).1 = flatS S' ++ [.block bb] := fun S' => by simp only [cfg, hK]
      have hc₂ : ∀ S', (cfg S' K).2 = (cfg (.ite ce .skip (.exit 0)) K).2 := fun _ => rfl
      rw [hc₁, hc₂, hB]
      cases b' <;> exact hd
    | iteUB hall =>
      have := hall _ hz
      rw [← truth_memEqC hx.mem, htz] at this; cases this

/-! ### A decided loop condition -/

/-- **A decided loop condition**: when true, into the body's `block`
(`while`, `for`) or the loop restarted (`do`, its body next); out of the loop by `exit 0`
when false. C takes the loop's step on its value. -/
theorem dec_step {i S K a' stk' m' v fp c k a stk m l t' P X t}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c)
    (hns : NoStutter S K) (ht : C.truth m v = some t) (hd : DecRAt fl X c k t (cfg S K).1 (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr (.val v fp) c k a stk m, log) l t' := by
  generalize hT : (cfg S K).1 = tl at hd
  generalize hB : (cfg S K).2 = B at hd
  cases hd with
  | @doCond X₀ body cnd _ _ b _ code _ _ cc cv _ K₁ _ hb hl hcr hk =>
    cases t
    · -- false: `exit 0` leaves the loop
      have h₁ : (cfg S K).1 = [.exit 0] := by simpa using hT
      obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
      cases hst with
      | @exit _ _ _ _ _ bs k' hout =>
        have hB' : (kflat K).2 = _ := hB
        rw [exitOut_kflat, hB'] at hout
        simp only [Lc.Cont.exitOut, Option.some.injEq, Prod.mk.injEq] at hout
        obtain ⟨rfl, rfl⟩ := hout
        exact .inr ⟨_, _, .inl (cstep_plusD (.doV ht)),
          .inl (.stmt (X := X₀) hx.act hx.ctx hx.vars (.run (n := 0) .null hk (by simp [cfg, flatS]) hx.mem) (Nat.le_refl _) hx.stk hx.dst)⟩
    · -- true: the next iteration of the loop
      obtain ⟨rfl, hK⟩ := cfg_nilD (by simpa using hT) hns
      rw [hB] at hK
      subst hK
      cases hst with
      | skipLoop =>
        exact .inr ⟨_, _, .inl (cstep_plusD (.doV ht)), .inl (.stmt (X := X₀) hx.act hx.ctx hx.vars
          (.run (.doWhile hb (.mk (.mk hl hcr))) hk (by simp [cfg, flatS, testIte]) hx.mem) (Nat.le_refl _) hx.stk hx.dst)⟩
  | @forCond X₀ cnd step body _ _ code _ _ cc cv _ b _ st _ K₁ _ _ hl hcr hb hs hk =>
    cases t
    · -- false: `exit 0` leaves the loop
      have h₁ : (cfg S K).1 = .exit 0 :: .block b :: flatS st := by simpa using hT
      obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
      cases hst with
      | @exit _ _ _ _ _ bs k' hout =>
        have hB' : (kflat K).2 = _ := hB
        rw [exitOut_kflat, hB'] at hout
        simp only [Lc.Cont.exitOut, Option.some.injEq, Prod.mk.injEq] at hout
        obtain ⟨rfl, rfl⟩ := hout
        exact .inr ⟨_, _, .inl (cstep_plusD (.forV ht)),
          .inl (.stmt (X := X₀) hx.act hx.ctx hx.vars (.run (n := 0) .null hk (by simp [cfg, flatS]) hx.mem) (Nat.le_refl _) hx.stk hx.dst)⟩
    · -- true: into the body's `block`
      have h₁ : (cfg S K).1 = .block b :: flatS st := by simpa using hT
      obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
      cases hst with
      | block =>
        have hK₀ : kflat K = (flatS st, _) := Prod.ext hK hB
        exact .inr ⟨_, _, .inl (cstep_plusD (.forV ht)), .inl (.stmt hx.act hx.ctx hx.vars
          (.run hb (.loopForTest hk (.mk (.mk hl hcr)) hb hs hK₀) (by simp [cfg, kflat]) hx.mem) (Nat.le_refl _) hx.stk hx.dst)⟩
  | @whileCond X₀ cnd body _ _ code _ _ cc cv _ bb _ K₁ _ hl hcr hb hk =>
    cases t
    · -- false: `exit 0` leaves the loop
      have h₁ : (cfg S K).1 = .exit 0 :: [.block bb] := by simpa using hT
      obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
      cases hst with
      | @exit _ _ _ _ _ bs k' hout =>
        have hB' : (kflat K).2 = _ := hB
        rw [exitOut_kflat, hB'] at hout
        simp only [Lc.Cont.exitOut, Option.some.injEq, Prod.mk.injEq] at hout
        obtain ⟨rfl, rfl⟩ := hout
        exact .inr ⟨_, _, .inl (cstep_plusD (.whileV ht)),
          .inl (.stmt (X := X₀) hx.act hx.ctx hx.vars (.run (n := 0) .null hk (by simp [cfg, flatS]) hx.mem) (Nat.le_refl _) hx.stk hx.dst)⟩
    · -- true: into the body's `block`
      have h₁ : (cfg S K).1 = [.block bb] := by simpa using hT
      obtain ⟨rfl, hK⟩ := cfg_consD h₁ hns
      cases hst with
      | block =>
        have hK₀ : kflat K = ([], _) := Prod.ext hK hB
        exact .inr ⟨_, _, .inl (cstep_plusD (.whileV ht)), .inl (.stmt hx.act hx.ctx hx.vars
          (.run hb (.loopWhile hk (.mk (.mk hl hcr)) hb hK₀) (by simp [cfg, kflat]) hx.mem) (Nat.le_refl _) hx.stk hx.dst)⟩

end VerifiedCC.Proof.Lower
