/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.InitString
import VerifiedCC.Proof.Lower.ExprMidEnter
import VerifiedCC.Proof.Lower.SimCall
import VerifiedCC.Proof.Lower.CallSearch
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.TypedMem

/-!
# The statement simulation at the flag

The statement step lemmas (`SimStmt*.lean`, `stmt_reach`) and the zero
initialisations' (`zeroH`) hold at either flag `fl` of the lowering.
Here they are put together for the expression match at the flag
(`exprMatchAt fl`):

* `exprFactsAt`: the facts of the expression match at `fl`
  (`ExprFactsAt fl`). Its start (`exprMatch_start`), resumptions, step
  (`exprMatch_step_all`), the first statement of its code
  (`exprMatch_codeOK`) and its call instructions (`exprMatch_call`) are
  proved at either flag;
* `stmtAt_reach`: the target's steps from a state matched to a C
  statement, at `fl`, with the step of a call instruction ready in C
  (`call_reach`, at either flag).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem

/-- **The facts of the expression match at the flag `fl`.** -/
-- atom: at `am := false` until A5-4b (`exprMatch_step_all`, `exprMatch_call`)
@[reducible] def exprFactsAt (fl : Bool) : ExprFactsAt fl false where
  EM _ us := exprMatchAt fl us
  resumesExt _ us := exprMatch_resumesExt us
  resumesInt _ us := exprMatch_resumesInt us
  start := by
    intro vo mem ps us _ _ P X e c k code B a a' stk m mL hA hX hinv h hm
    exact .inl ⟨exprMatch_start hA hX hinv.typed h, hm⟩
  step := by
    intro vo mem ps us _ hS E log i S K a' stk' m' e c k a stk m l t' hms hinv hnc hlr h
    exact exprMatch_step_all hS hms hinv hnc hlr h
  codeOK := by
    intro vo mem ps us _ _ P X e c k a m mL code B a' hA hX h
    exact exprMatch_codeOK hA hX h
  call := by
    intro vo mem ps us _ hS E log i dst f sig args K a' stk' m' e c k a stk m hms hinv
    exact exprMatch_call hS hms hinv

/-- **The statement simulation at the flag `fl`**: every step of the
target from a state matched to a C statement is matched (`ReachAt fl`).
A call instruction ready in C steps by `call_reach`. -/
-- atom: at `am := false` until A5-4b (`exprFactsAt`, `initStore_init`)
theorem stmtAt_reach {fl : Bool} {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.stmt s k a stk m)) (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtFacts_stmt_of_call (exprFactsAt fl) rfl
    (fun hS => by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hms hinv hR h; exact call_reach hS hms hinv hR h)
    hS hms hinv hlr h

/-- **The steps of a matching state at the flag `fl`**: every step of
the target from a state matched by `MSAt` at `fl` (at a statement, an
expression, a return or the environment), with the source invariant and
the target's `LcRes`, is matched (`ReachAt fl`). The expression's steps
are `exprMatch_step_all` and, at a call instruction, `exprMatch_call`
then `call_reach`; the returns' and the environment's are `ret_step` and
`wait_step`; the windows of the return of a result in memory
(`MSAt.retMem`) are `retMemWin_reach`. -/
-- atom: at `am := false` until A5-4b (`exprFactsAt`, `initStore_init`)
theorem msAt_reach {fl : Bool} {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log i t s₁ l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i t s₁) (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps s₁) (hlr : LcRes t)
    (h : Lc.Step us E log t l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (s₁, log) l t' := by
  cases hms with
  | stmt hA hX hV hs hi hstk hd => exact stmtAt_reach hS (.stmt hA hX hV hs hi hstk hd) hinv hlr h
  | @memExpr W e c k bs a stk m S K a' stk' m' P X n code n' post L B hA htm hX hV hm hW hmea hc hk hcode hme hi hstk hdc =>
    by_cases hstut : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')
    · exact exprStep_stutter (.memExpr hA htm hX hV hm hW hmea hc hk hcode hme hi hstk hdc) h hstut
    · exact memExpr_step hS hA htm hX hV hm hW hmea hc hk hcode hme hi hstk hdc hinv hstut hlr.1 h
  | @memLv lv r ty kl k a stk m S K a' stk' m' P X n cl aa n₁ code p kk sz L B hA hX hV hml hcf hne hm hkk hvol hcp hk hcode
      hme hi hstk hdc =>
    by_cases hstut : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')
    · exact exprStep_stutter (.memLv hA hX hV hml hcf hne hm hkk hvol hcp hk hcode hme hi hstk hdc) h hstut
    · exact memLv_step hS hA hX hV hml hcf hne hm hkk hvol hcp hk hcode hme hi hstk hdc hinv hstut hlr.1 h
  | @expr e c k a stk m S K a' stk' m' P X hA hX hV hc hi hstk hd hrn =>
    have hms := MSAt.expr (EM := exprMatchAt fl us) (ps := ps) (us := us) hA hX hV hc hi hstk hd hrn
    rcases notCall_or (S := S) with hn | ⟨dst, f, sig, args, rfl⟩
    · rcases exprMatch_step_all hS hms hinv hn hlr h with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, -⟩
      · exact hr
      · obtain ⟨c₂, l₂⟩ := s₂
        dsimp only at he hms₂; subst he
        have hl₂ : l₂ = log := by simpa using star_log hs₂
        subst hl₂
        exact Reach.prepend hs₂ (stmtAt_reach hS hms₂ (InvAt.star hS.units hS.objs (SettingAt.novol hS) hs₂ hinv) hlr h)
    · rcases exprMatch_call (E := E) (log := log) hS hms hinv with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, -⟩
      · exact call_reach hS hms hinv hr h
      · obtain ⟨c₂, l₂⟩ := s₂
        dsimp only at he hms₂; subst he
        have hl₂ : l₂ = log := by simpa using star_log hs₂
        subst hl₂
        exact Reach.prepend hs₂ (stmtAt_reach hS hms₂ (InvAt.star hS.units hS.objs (SettingAt.novol hS) hs₂ hinv) hlr h)
  | @ret v k a stk m K a' stk' m' P hA hk hrv hstk hd hm hrn =>
    -- A callee with a result object, into an internal caller.
    by_cases hri : ∃ p dst K₀ a'' stk₀, a.resDest = some p ∧ stk' = .internal dst K₀ a'' :: stk₀
    · obtain ⟨p, dst, K₀, a'', stk₀, hp, rfl⟩ := hri
      exact retRes_internal_reach (exprMatch_noTmpsSusp fl us) hinv hp hA hk hstk hd hm hrn h
    refine Matched.reach (ret_step (i := i) hS.units hS.novol hS.rets (exprMatch_resumesInt us) (.ret hA hk hrv hstk hd hm hrn)
      hinv hlr (fun dst K₀ a'' stk₀ he => ?_) h)
    cases hr : a.resDest with
    | none => rfl
    | some p => exact (hri ⟨p, dst, K₀, a'', stk₀, hr, he⟩).elim
  | retMem hp hA hn hal hps hst hstk hd hw =>
    exact retMemWin_reach hS.units hS.novol (exprMatch_noTmpsSusp fl us) hinv hp hA hn hal hps hst hstk hd hw h
  | wait hstk hd hm =>
    exact Matched.reach (wait_step (i := i) hS.units hS.novol hS.lower hS.defs (exprMatch_resumesExt us) (.wait hstk hd hm)
      hinv hlr h)
  | halted => cases h
  | trapped => cases h
  | refused => cases h

/-- **The backward simulation at the flag `fl`**, for the expression
match at `fl`, from the setting at `fl`: its steps are `msAt_reach`, its
progress `rel_progress`. -/
def bsimAt (fl : Bool) {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us) (E : C.EnvSpec) :
    BSim (Lc.lts us E) (C.openLTS (srcL ps) E) where
  R := RelAt (exprMatchAt fl us) ps us ⟨fl, vo, false, false, mem⟩ E
  final := fun h hf => RelAt.final h hf
  ub := fun h hu => RelAt.ub h hu
  envBad := fun h hu => RelAt.envBad h hu
  trap := fun h ht => RelAt.trap h ht
  progress := fun h hf => by
    rcases rel_progress hS.rets (fun hA hX hc => (exprFactsAt fl).codeOK hS hA hX hc) h hf with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  step := fun {i t s l t'} h hst => by
    obtain ⟨t, log⟩ := t
    obtain ⟨t₁, log₁⟩ := t'
    obtain ⟨hst, hl⟩ := hst
    dsimp only at hst hl; subst hl
    exact RelAt.reach hS.objs hS.novol hS.units h (fun hlr => lcRes_step hlr hst) fun s₁ hms hinv hlr => msAt_reach hS hms hinv hlr hst

/-- **The lowering at the flag `fl` refines its C sources**, from the
setting at `fl` and a startup memory whose objects have positive sizes
(`ObjPos`), for units whose retained declarations (`Profiles.retained`)
have `RetainedOK`'s facts (the startup memory's volatile facts
`volDeclOK_init` and `volSyms_init` take them): `Lower.correct`'s
conclusion at `fl`. `correctAt` derives the setting, the positive object
sizes and each unit's `Admit`, and passes `RetainedOK` on: the setting from the lowering at `fl` and the linked
source's `WF` (`settingAt`; the units' lowerings alone do not give it,
since two of them may define one external symbol, C17 6.9p5), and the
object sizes from the lowering and the startup memory's `InitMem`
(`objPos_init`). The memory is a startup memory up to
recorded placement facts (`Progress.InitMemUpTo`), as in
`CorrectStatement`. -/
-- atom: at `am := false` until A5-4b (`bsimAt`)
theorem refinesAt {fl vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us) {E : C.EnvSpec} {m₀ : C.Mem}
    (hk : RetainedOK (srcL ps)) (hm : Progress.InitMemUpTo (srcL ps) m₀) (hpos : CStep.ObjPos m₀)
    (hA : ∀ (u : Nat) P, (srcL ps).units[u]? = some P → Admit P) :
    Refines (Lc.lts us E) (.wait [] m₀, []) (C.openLTS (srcL ps) E) (.wait [] m₀, []) := by
  refine (bsimAt fl hS E).refines (i := 0) ?_
  refine ⟨rfl, .inr ⟨.wait [] m₀, .refl _, .wait .nil (fun _ => trivial) (C.Mem.MemEq.refl _), ?_⟩⟩
  refine ⟨?_, trivial⟩
  exact ⟨Progress.sInv_init hm, fun m h => (by cases h; exact hpos), (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun m h => by cases h; exact (funBlocks_init hm.1 : FunBlocks _ { m₀ with constraints := [] }),
    (fun m h => by cases h; exact (volDeclOK_init hS.wf hk hA hm.1 : VolDeclOK { m₀ with constraints := [] })),
    (fun m h => by cases h; exact (globalTys_init hm.1 : GlobalTys _ { m₀ with constraints := [] })),
    (fun m h => by cases h; exact (volSyms_init hS.wf hk hA hm.1 : VolSyms _ { m₀ with constraints := [] })),
    by simp [StateDesig], by simp [StatePT], hS.wf,
    fun m h => by cases h; exact (CStep.expAddr_init hm.1 : CStep.ExpAddr { m₀ with constraints := [] }),
    (fun m h => by cases h; exact fun _ h => nomatch h), trivial, fun _ h => nomatch h⟩

/-- **The setting at the flag `fl`, from the lowering**: units that
lower at `fl`, each retaining its retained list
(`LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps)`), and link are `SettingAt ⟨fl, vo, false, am, mem⟩`, with the
facts of their definitions, results and objects (`sliceFacts_setting`), at
any `mem`: the lowering types its units at `mem := false`, and the typing at
`mem := true` admits them too (`checkAt_mem`). -/
theorem settingAt {am mem : Bool} {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
    (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hwf : (srcL ps).WF) : SettingAt ⟨fl, vo, false, am, mem⟩ ps us := by
  obtain ⟨hD, hR, hO⟩ := sliceFacts_setting hl
  have ht := SF.lowerAt_units hl
  have hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps) := ⟨rfl,
    fun P hP => by simpa using checkAt_mem (ht P hP).1 mem, fun P hP => (ht P hP).2,
    fun P hP _ hd _ hb => SF.defIncomingFlAt hl hP hd hb,
    fun P hP => SF.memResAt hl hP,
    fun P hP _ hd _ hb => SF.defIncomingTyAt hl hP hd hb⟩
  have hpt : BodiesPT (srcL ps) := bodiesPT_of_admit fun _ _ hP => admit_of_intake (VolFree.inSlice_of_lowers hl hP)
  exact ⟨hl, hU, hD, hR, hO, hwf,
    ⟨objsVolOK_objs_of_lower hl, hpt, autoVolOK_of_lower hl, fun _ _ _ _ hd => bodyVars_nodup hU hd⟩⟩

/-- **The lowering at the flag `fl` refines its C sources**: units that
lower at `fl` (`LowersAt`), whose retained declarations
(`Profiles.retained`) have `RetainedOK`'s facts (for a declaration kept
solely by retention, such as an unused one the commons rewrite retains,
docs/design/COMMONS.md, section 3, neither the intake's `Good` facts nor
`Linked.WF.objTypes`' size check apply) and that link, run from a startup memory of their C sources
(up to recorded placement facts, `Progress.InitMemUpTo`, as in
`CorrectStatement`), refine them. At `true` this is `Lower.correct`'s
conclusion (`Final.lean`: `lower` is `lowerAt true` since #692's S3b),
covering the floats slice; at `false` it is the integer slice's. Both
come with `TypedAt fl` and `Scoped` from the
lowering itself (`SF.lowerAt_units`: `lowerKAt fl` runs
`sourceCheckAt fl`). -/
-- atom: at `am := false` until A5-4b (`bsimAt`)
theorem correctAt {fl vo mem : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {m₀ : C.Mem}
    (hl : LowersAt ⟨fl, vo, false, false, mem⟩ (Profiles.retained ps) ps us) (hk : RetainedOK (srcL ps))
    (hwf : (srcL ps).WF) (hm : Progress.InitMemUpTo (srcL ps) m₀) :
    Refines (Lc.lts us E) (.wait [] m₀, []) (C.openLTS (srcL ps) E) (.wait [] m₀, []) :=
  refinesAt (settingAt hl hwf) hk hm
    (objPos_init (m₀ := { m₀ with constraints := [] }) hl (SF.lowerAt_units hl) hm.1 : CStep.ObjPos _)
    (fun _ _ hP => admit_of_intake (VolFree.inSlice_of_lowers hl hP))

end VerifiedCC.Proof.Lower
