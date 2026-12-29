/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemCall

/-!
# The destination of a structure assignment from a call returned in memory

`x = f(args);` (`LowSAt.assignMem`; Quake Q5 PR C2-low-1b-iii-B-2): the
lowering evaluates the destination's address first, then makes the call,
then copies the result object's bytes. C's assignment operands are
unsequenced (C17 6.5.16p3); the simulation is backward and takes the C
order that evaluates the left operand first, a valid one (`MemCtx`).

`memLv_step`: while the destination's code runs (`MSAt.memLv`), a step
of it is matched as `memExpr_kidStep` matches one of a call's operands,
through the destination's decomposition (`MLAt.decomp`) in the context
of the assignment's left operand; the destination stays of no effect
(`NoEffR.rstarB`), so its heads are no combined redex, no
`__builtin_trap()` and no volatile access. Once its code has run, C
catches up to its designator (`MLAt.catchUp`), and the call is matched
in the context `MemCtx.assignR` (`memExpr_step`).

Owner: Quake Q5 PR C2-low-1b-iii-B-2.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress
open VerifiedCC.Sem VerifiedCC.C.Mem

/-- The left operand of an assignment whose right one is in source form
is an evaluation context. -/
theorem isCtx_assignL (lv r : Ast.Expr) (ty : QualType) :
    IsCtx (fun x => C.RExpr.op (.assign lv r) ty [x, .src r]) := by
  simpa using isCtx_mid (.assign lv r) ty [] [.src r]

theorem assignL_seqEq {lv r : Ast.Expr} {ty : QualType} {x y : C.RExpr}
    (h : SeqEq (.op (.assign lv r) ty [x, .src r]) y) : ∃ y', y = .op (.assign lv r) ty [y', .src r] ∧ SeqEq x y' := by
  cases h with
  | op hs =>
    cases hs with
    | cons h₁ hs =>
      cases hs with
      | cons h₂ hs => cases hs; cases h₂; exact ⟨_, rfl, h₁⟩

/-- `NoEffR.rstar`, with perhaps one more step of any redex (`RStarB`):
a builtin's value fills no redex of an expression of no effect. -/
theorem NoEffR.rstarB {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStarB L a x m x' m')
    (hx : NoEffR x) : NoEffR x' := by
  obtain ⟨x₁, m₁, hs, ⟨rfl, rfl⟩ | ⟨r, r', hp, hr⟩⟩ := h
  · exact hx.rstar hs
  have hx₁ := hx.rstar hs
  unfold C.PlugRed at hp
  split at hp
  · rename_i hb
    have := (hx₁.plugRet hp).not_builtin
    rw [this] at hb; cases hb
  · obtain ⟨h₁, h₂⟩ := hx₁.plug hp
    exact h₂ (h₁.red hr)

/-- The match of a call not yet unfolded asks nothing of the temporaries
or the memory. -/
theorem MemMRAt.src_any {X : ECtx} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {fl : Bool} {r : Ast.Expr} {n code n'}
    (h : MemMRAt X G ρ m fl (.src r) n code n') : MemMRAt X G ρ' m' fl (.src r) n code n' := by
  cases h with
  | src h₁ h₂ h₃ => exact .src h₁ h₂ h₃

/-- **The destination of `x = f(args);` in mid-evaluation** is typed
(`MemRAt.assignOp`; the assignment itself is refused by `TRAt`, its right
operand being a call returned in memory) and of `GR`, at any `mem`. -/
theorem InvAt.memLv {fl vo am mem : Bool} {ps : List Program} [Profiles ps] {lv : Ast.Expr} {fn args fty gen rty rc rl ty kl c k a stk m}
    {T cs es} (hrm : C.retInMem T cs es fty.ret.ty = true)
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps
      (.expr (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [kl, .src (.mk (.call fn args fty gen) rty rc rl)])
        c k a stk m)) :
    ∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, true⟩ kl ∧ GR (srcL ps) a kl := by
  obtain ⟨q, hq⟩ := C.comp_of_retInMem hrm
  have hnt₀ : ∀ {Y : Typed.Ctx} {mm}, ¬TRAt Y ⟨fl, vo, false, am, mm⟩ (.src (.mk (.call fn args fty gen) rty rc rl)) :=
    fun ht => by
      cases ht with
      | src h => exact srcT_call_notComp h q hq
  have hp : C.Plug (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [kl, .src (.mk (.call fn args fty gen) rty rc rl)])
      (.src (.mk (.call fn args fty gen) rty rc rl)) (.val .undef [])
      (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [kl, .val .undef []]) := by
    simpa using isCtx_mid (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [kl] []
      (.src (.mk (.call fn args fty gen) rty rc rl)) (.val .undef [])
  have hnt : ∀ {Y : Typed.Ctx} {mm}, ¬TRAt Y ⟨fl, vo, false, am, mm⟩
      (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [kl, .src (.mk (.call fn args fty gen) rty rc rl)]) :=
    fun ht => hnt₀ (trAt_redex hp ht)
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  have hgr : GR (srcL ps) a (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty
      [kl, .src (.mk (.call fn args fty gen) rty rc rl)]) := by
    rcases hg with hg | ⟨_, E, body, hp, _⟩
    · exact hg
    · cases hp
  have hse : ¬SETAt ps ⟨fl, vo, false, am, mem⟩
      (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [kl, .src (.mk (.call fn args fty gen) rty rc rl)]) c k a := by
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
      | assignOp _ _ _ _ htl _ => exact ⟨P, hP, htl, gr_kid hgr (by simp)⟩
      | tr ht _ => exact (hnt ht).elim

section
variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

/-- **A step of the destination's code of `x = f(args);`**
(`MSAt.memLv`): as a step of a call's operands (`memExpr_kidStep`), in the
context of the assignment's left operand (`isCtx_assignL`). Once the
destination's code has run, C catches up to its designator `q`, and the
step is the call's, matched in the context `MemCtx.assignR`
(`memExpr_step`), whose `copy` has its destination's address evaluate to
`q`. C reaches the match after the step, or goes wrong. -/
theorem memLv_step {vo am mem : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' lv r ty kl k a stk m l t' P}
    {X : SCtx} {n cl aa n₁ code p kk sz L B}
    (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hml : MLAt X.E (a'.ctx us) a'.temps m fl kl n cl aa n₁) (hcfl : CallFree cl) (hkl : NoEffR kl)
    (hmr : MemMRAt X.E (a'.ctx us) a'.temps m fl (.src r) n₁ code (p + 1))
    (hkk : lv.ty.ty = .composite kk) (hvol : lv.ty.quals.volatile = false) (hcp : AggCopy X.E kk sz)
    (hk : LowKAt fl X k L B)
    (hcode : cfg S K = (cl ++ code ++ .instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz)) ::
      .endFull :: L, B))
    (hme : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (.op (.assign lv r) ty [kl, .src r]) .discard k a stk m))
    (hns : NoStutter S K) (hres : ActRes a'.fn S K)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (.op (.assign lv r) ty [kl, .src r]) .discard k a stk m, log) l t' := by
  have hAt := hA.atomR hS.lower
  rw [← hX] at hAt
  have hmi : C.MInv m := hinv.sinv.1.1
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hX]; rfl
  have hKA := isCtx_assignL lv r ty
  have htm : a'.tmps = [] := hA.tmps
  have hA' : ActRAt fl ps us P a { a' with tmps := [] } := by
    have ha' : { a' with tmps := [] } = a' := by
      cases a'
      simp only at htm
      simp [htm]
    rw [ha']; exact hA
  cases hmr with
  | @src fn args fty gen rty rc rl _ _ _ _ hlow hcf hrm =>
  obtain ⟨P', hP', hty, hgr⟩ := hinv.memLv hrm
  rw [hA.prog] at hP'; cases hP'
  by_cases hcl : cl = []
  · -- The destination's code has run: C catches up to its designator.
    subst hcl
    have hcu := MLAt.catchUp (F := ⟨fl, vo, false, am, true⟩) (m := m) hAt hE hml rfl hgr hty
    rcases hcu.run hKA (E := E) (c := .discard) (kk := k) (stk := stk) (log := log) with ⟨q, fp, hq, hstar⟩ | hb
    rotate_left
    · exact .inl hb
    have hle : n₁ ≤ p := by
      obtain ⟨-, -, h₁, h₂⟩ := memCall_temps hlow; omega
    have hW : MemCtxAt X.E (a'.ctx us) a'.temps (.assignR lv (.mk (.call fn args fty gen) rty rc rl) ty q fp) n₁ (p + 1)
        [.instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz))] :=
      .assignR hkk hvol hcp ⟨_, _, _, _, _, _, _, rfl⟩ hle fun ρ' hag => by
        rw [← eval_agree hag aa (MLAt.bounds hml).2.2]; exact hq
    have hinv' := InvAt.star hS.units hS.objs (SettingAt.novol hS) hstar hinv
    refine ReachAt.pre hstar ?_
    exact memExpr_step (bs := []) (e := .src (.mk (.call fn args fty gen) rty rc rl)) hS hA' htm hX hV (.src hlow hcf hrm) hW
      (.inr rfl) (.inl ⟨rfl, rfl, fun _ _ h => nomatch h⟩) hk (by rw [hcode]; simp) hme hi hstk hdc hinv' hns hres hst
  have hdec := MLAt.decomp hAt hE hml hcl hgr hty
  have hcode₁ : (cfg S K).1 = cl ++ (code ++ .instr (.copy aa (.temp ⟨p⟩) sz
      (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz)) :: .endFull :: L) := by
    rw [hcode]; simp
  -- The new state, from the match of the destination after the step.
  have hfin : ∀ {s' : St} {ρ' : Cfg.Temps} {mC' mL' : C.Mem} {y : C.RExpr} {c' : List St},
      Lc.Step us E log (.stmt S K a' stk' m') none (.stmt s' K { a' with temps := ρ' } stk' mL') →
      (kflat K).1 = c' ++ (code ++ .instr (.copy aa (.temp ⟨p⟩) sz
        (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz)) :: .endFull :: L) →
      MLAt X.E (a'.ctx us) ρ' mC' fl y n (flatS s' ++ c') aa n₁ → CallFree (flatS s' ++ c') → NoEffR y →
      MemEq mC' mL' →
      MSAt EM ps us fl (meas s' K) (.stmt s' K { a' with temps := ρ' } stk' mL')
        (.expr (.op (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty [y, .src (.mk (.call fn args fty gen) rty rc rl)])
          .discard k a stk mC') := by
    intro s' ρ' mC' mL' y c' hst' hK₁ hmy hcfy hny hmem'
    refine .memLv (hA.temps ρ' fun _ hp => lcStep_resTemp_stk hst' (hA.resW hres hp).1) hX hV hmy hcfy hny
      (.src hlow hcf hrm) hkk hvol hcp hk ?_ hmem' (Nat.le_refl _) hstk hdc
    simp only [cfg, hK₁, List.append_assoc]
    rw [show (kflat K).2 = B from congrArg Prod.snd hcode]
  rcases hdec with hw | ⟨Kx, h, n₀, c₀, r₀, n₀', tail₀, hK, hrs, hc₀, hlo, ho, hgh, hth, hmc⟩ |
    ⟨Kx, h, n₀, c₀, p₀, n₀', tail₀, hK, hrs, hc₀, hlo, ho, hgh, hth, hmc⟩
  · exact .inl (hw.ctx hKA).bad
  rotate_left
  · -- A member's `ptrAdd` (`ownL_step`).
    have hcs : (srcL ps).comps a.unit = X.E.P.composites := by
      rw [CStep.comps_of_unit hA.prog, hX]; rfl
    obtain ⟨s, rfl, hwr, hsh, -, hok₁, hok₂⟩ := ownL_step hAt hE hmi hcs ho hgh hth
    rw [hc₀] at hcode₁ hcfl
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode₁) hns
    have hnc : NotCall S := fun x hx => by
      have := hcfl.head; rw [hx] at this; cases x <;> simp_all [St.callFree, Cfg.isCall]
    obtain ⟨rfl, hstep | ⟨hstuck, -⟩⟩ := lcStep_code hsh hnc hst
    rotate_left
    · exact .inl ((((hok₂ (codeStuck_memEq hme hstuck)).ctx hK).pre hrs).ctx hKA).bad
    obtain ⟨ρ', mL', s', hcs', rfl⟩ := hstep
    obtain ⟨mC', hcs'', hmem'⟩ := codeStep_memEq hme hcs'
    rcases hok₁ ρ' mC' s' hcs'' with hw | ⟨h', hrs', hml'⟩
    · exact .inl (((hw.ctx hK).pre hrs).ctx hKA).bad
    have hag := codeStep_agree hcs'' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
    have hme' := hmc ρ' mC' h' (flatS s' ++ []) (by simpa using hml') hag
    have hrs₂ := hrs.trans (hrs'.ctx hK)
    have hcfs : CallFree (flatS s' ++ [] ++ tail₀) := by
      simpa using (codeStep_callFree hcs'' hcfl.head).append hcfl.tail
    rcases RStar.star (E := E) (c := .discard) (k := k) (stk := stk) (log := log) (hrs₂.ctx hKA) with hstar | hbad
    rotate_left
    · exact .inl hbad
    have hlt := codeStep_meas hcs'' K
    refine .inr ⟨meas s' K, _, .inr ⟨hstar, by omega⟩, .inl (hfin (c' := tail₀) hst (by simpa using hK₁)
      (by simpa using hme') (by simpa using hcfs) (hkl.rstar hrs₂) hmem')⟩
  have hnh : NoEffR h := ((hkl.rstar hrs).plug (hK h h)).1
  rcases ho.headOf with hho | ⟨ty', nm, fe, rfl, rfl⟩ | hvh | ⟨hat, -⟩
  rotate_left
  · exact hnh.not_trap.elim
  · exact (hnh.not_volHead hvh).elim
  · exact (hnh.not_atomHead hat).elim
  obtain ⟨s, rest, rfl, hsh⟩ := hho.cons
  rw [hc₀] at hcode₁ hcfl
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode₁) hns
  have hnc : NotCall S := fun x hx => by
    have := hcfl.head; rw [hx] at this; cases x <;> simp_all [St.callFree, Cfg.isCall]
  have henv : NodeEnv X.E (a'.ctx us) (srcL ps) a h m :=
    ⟨hAt, rfl, hmi, hinv.pos m rfl, by rw [CStep.comps_of_unit hA.prog, hX]; rfl,
      by rw [CStep.enums_of_unit hA.prog, hX]; rfl, (((hinv.volAcc hS.novol).ctx hKA).star hrs).ctx hK, hinv.expAddr m rfl,
      hS.novol.volParam hinv.acts.1⟩
  have hok := own_headOK (stepPartsAt fl) henv hE hgh hth ho hnh.not_comb (by rintro rfl; exact hsh)
    (fun i hi => by subst hi; exact hsh.1) hnh.not_atomHead
  obtain ⟨-, hwr, -⟩ := MRAt.bounds ho.toMR
  obtain ⟨rfl, hstep | ⟨hstuck, -⟩⟩ := lcStep_code hsh hnc hst
  rotate_left
  · exact .inl ((((hok.2 (codeStuck_memEq hme hstuck)).ctx hK).pre hrs).ctx hKA).bad
  obtain ⟨ρ', mL', s', hcs', rfl⟩ := hstep
  obtain ⟨mC', hcs'', hmem'⟩ := codeStep_memEq hme hcs'
  rcases hok.1 ρ' mC' s' hcs'' with hw | ⟨h', hrs', hmr'⟩
  · exact .inl (((hw.ctx hK).pre hrs).ctx hKA).bad
  have hag := codeStep_agree hcs'' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
  obtain ⟨e', hrs'', hse⟩ := hrs'.ctx hK
  have hrs₂ := hrs''.pre hrs
  have hcfs : CallFree (flatS s' ++ rest ++ tail₀) := by
    have := hcfl.tail
    simpa using (codeStep_callFree hcs'' hcfl.head).append this
  have hmy := hmc ρ' mC' h' (flatS s' ++ rest) hmr' hag
  obtain ⟨yW, hryW, hsyW⟩ := hrs₂.ctx hKA
  obtain ⟨y', rfl, hsy'⟩ := assignL_seqEq hsyW
  rcases RStarB.star (E := E) (c := .discard) (k := k) (stk := stk) (log := log) hryW with hstar | hbad
  rotate_left
  · exact .inl hbad
  have hlt := codeStep_meas hcs'' K
  refine .inr ⟨meas s' K, _, .inr ⟨hstar, by omega⟩, .inl (hfin (c' := rest ++ tail₀) hst (by simpa using hK₁)
    (by simpa using (hmy.seqEq hse).seqEq hsy') (by simpa using hcfs) (NoEffR.seqEq hsy' (hkl.rstarB hrs₂)) hmem')⟩

end

end VerifiedCC.Proof.Lower
