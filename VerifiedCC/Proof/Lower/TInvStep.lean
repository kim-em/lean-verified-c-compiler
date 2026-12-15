/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInv
import VerifiedCC.Proof.Lower.Acts

/-!
# The typing invariant along every C step

`TInv` (`TInv.lean`): the statement, expression and continuations of
every activation of a C state have the typing facts of `Typed1`. It is
preserved by every step of the C semantics of units with `Typed1`
(`TInv.cstep`): statements start their parts (`Typed1.stmt` of each
statement form), continuations hand on theirs (`TypedK`), the value of a
full expression is used as its typed context (`TypedC`) says, redex
steps keep the source parts typed (`TInv.rstep`), calls suspend the
caller with a hole (`plug_TR`) and enter a typed definition
(`tinv_entry`), and returns fill the hole.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep

section
open VerifiedCC.C

variable {L : Linked}

theorem allocLocals_same {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

theorem bindParams_same {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ih

end

variable {ps : List Program}

theorem ActT.congr {a a' : C.Act} {f : Typed1.Ctx → QualType → Prop} (h : ActT ps a f)
    (hs : a'.unit = a.unit ∧ a'.fn = a.fn ∧ a'.body = a.body) : ActT ps a' f := by
  obtain ⟨hu, hf, hb⟩ := hs
  obtain ⟨P, hP, h⟩ := h
  refine ⟨P, hu ▸ hP, ?_⟩
  have : actY P a' = actY P a := by simp [actY, hb]
  rw [this, hf]; exact h

theorem ActT.mono {a : C.Act} {f g : Typed1.Ctx → QualType → Prop} (h : ActT ps a f) (hfg : ∀ Y ret, f Y ret → g Y ret) :
    ActT ps a g := by
  obtain ⟨P, hP, h⟩ := h; exact ⟨P, hP, hfg _ _ h⟩

theorem typedK_breakOut {Y ret} : ∀ {k : C.Cont} {bs k'}, k.breakOut = some (bs, k') → TypedK Y ret k → TypedK Y ret k'
  | .stop, _, _, h, _ => by cases h
  | .seq _ k, _, _, h, ht => typedK_breakOut (k := k) h ht.2
  | .initRest _ _ _ k, _, _, h, ht => typedK_breakOut (k := k) h ht.2
  | .endBlock _ k, bs, k', h, ht => by
    simp only [C.Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    exact typedK_breakOut (k := k) h ht
  | .loopWhile _ _ k, _, _, h, ht => by cases h; exact ht.2.2.2
  | .loopDo _ _ k, _, _, h, ht | .loopFor _ _ _ k, _, _, h, ht => by cases h; exact ht.2

theorem typedK_continueAt {Y ret} :
    ∀ {k : C.Cont} {bs k'}, k.continueAt = some (bs, k') → TypedK Y ret k → TypedK Y ret k'
  | .stop, _, _, h, _ => by cases h
  | .seq _ k, _, _, h, ht => typedK_continueAt (k := k) h ht.2
  | .initRest _ _ _ k, _, _, h, ht => typedK_continueAt (k := k) h ht.2
  | .endBlock _ k, bs, k', h, ht => by
    simp only [C.Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    exact typedK_continueAt (k := k) h ht
  | .loopWhile .., _, _, h, ht => by cases h; exact ht
  | .loopDo .., _, _, h, ht | .loopFor .., _, _, h, ht => by cases h; exact ht

theorem typedF_recordEv {stk : List C.Frame} (h : ∀ f ∈ stk, TypedF ps f) (ev : C.Event) :
    ∀ f ∈ C.recordEv stk ev, TypedF ps f := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h => exact h
  | .pending f args hist rt e c k a :: stk, h =>
    intro g hg
    simp only [C.recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.pending f args hist rt e c k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)

theorem typedF_cons {f : C.Frame} {stk : List C.Frame} (h : TypedF ps f) (hs : ∀ g ∈ stk, TypedF ps g) :
    ∀ g ∈ f :: stk, TypedF ps g := by
  intro g hg
  simp only [List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact h
  · exact hs g hg

/-- Filling a typed expression's hole keeps it typed. -/
theorem ExprT.plug {e e' r r' : C.RExpr} {c k a} (h : ExprT ps e c k a) (hp : C.Plug e r r' e') 
    (hr : ∀ Y, TR Y r') (hn : NotSrc r') : ExprT ps e' c k a :=
  h.mono fun _ _ ⟨ht, hc, hk⟩ => ⟨(plug_TR hp ht).2 (hr _), hc.notSrc (plug_notSrc hp hn), hk⟩

theorem stmt_ite {Y ret} {c : Ast.Expr} {t e : Stmt} (h : Typed1.stmt Y ret (.ite c t e) = true) :
    Typed1.expr Y c = true ∧ Typed1.stmt Y ret t = true ∧ Typed1.stmt Y ret e = true := by
  simp only [Typed1.stmt, Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.2, h.2⟩

theorem stmt_while {Y ret} {c : Ast.Expr} {b : Stmt} (h : Typed1.stmt Y ret (.while c b) = true) :
    Typed1.expr Y c = true ∧ Typed1.isScalar c = true ∧ Typed1.stmt Y ret b = true := by
  simp only [Typed1.stmt, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem stmt_doWhile {Y ret} {c : Ast.Expr} {b : Stmt} (h : Typed1.stmt Y ret (.doWhile b c) = true) :
    Typed1.expr Y c = true ∧ Typed1.isScalar c = true ∧ Typed1.stmt Y ret b = true := by
  simp only [Typed1.stmt, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem stmt_for {Y ret} {c st : Option Ast.Expr} {b : Stmt} (h : Typed1.stmt Y ret (.for c st b) = true) :
    (∀ e, c = some e → Typed1.expr Y e = true ∧ Typed1.isScalar e = true) ∧
      (∀ e, st = some e → Typed1.expr Y e = true) ∧ Typed1.stmt Y ret b = true := by
  simp only [Typed1.stmt, Bool.and_eq_true] at h
  refine ⟨fun e he => ?_, fun e he => ?_, h.2⟩
  · subst he; simpa using h.1.1
  · subst he; exact h.1.2

/-- **Every C step keeps the typing invariant**, for units with
`Typed1`. -/
theorem TInv.cstep (hT : ∀ P ∈ ps, Typed1 P) {E : C.EnvSpec} {log : List C.Event} {s s' : C.State} {l}
    (h : C.Step (srcL ps) E log s l s') (hs : TInv ps s) : TInv ps s' := by
  cases h with
  | nullSeq => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => by simp only [TypedK, Typed1.stmtList, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩, hs.2⟩
  | nullSeqEnd => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨h₁, h.2⟩, hs.2⟩
  | nullEnd => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨h₁, h⟩, hs.2⟩
  | nullWhile => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨by simp [Typed1.stmt, h.1, h.2.1, h.2.2.1], h.2.2.2⟩, hs.2⟩
  | nullDo => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨.src (.inl (stmt_doWhile h.1).1), h.1, h.2⟩, hs.2⟩
  | nullForStep => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨.src (.inl ((stmt_for h.1).2.1 _ rfl)), h.1, h.2⟩, hs.2⟩
  | nullFor => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨h.1, h.2⟩, hs.2⟩
  | nullStop => exact hs.2
  | exprS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨.src (.inl h₁), trivial, h⟩, hs.2⟩
  | @block xs body _ _ _ _ _ _ _ hal =>
    refine ⟨ActT.congr (hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨rfl, ?_, h⟩) (allocLocals_same hal), hs.2⟩
    cases body
    simp only [Typed1.stmt, Typed1.stmts, Bool.and_eq_true] at h₁; exact h₁.2
  | blockUB => trivial
  | @initS x steps _ a _ _ _ lv _ hlv =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, rfl, ?_, h⟩, hf⟩
    have hv : (actY P a).varTy x = some lv.type := by
      unfold C.Act.localVar at hlv
      simp only [Typed1.Ctx.varTy, actY, hlv, Option.map_some]
    simp only [Typed1.stmt, hv, List.all_eq_true] at h₁
    exact fun st hst => h₁ st (List.mem_append_right _ hst)
  | @initAgg x steps _ a _ _ _ lv _ _ _ hlv =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, rfl, ?_, h⟩, hf⟩
    have hv : (actY P a).varTy x = some lv.type := by
      unfold C.Act.localVar at hlv
      simp only [Typed1.Ctx.varTy, actY, hlv, Option.map_some]
    simp only [Typed1.stmt, hv, List.all_eq_true] at h₁
    exact fun st hst => h₁ st (List.mem_append_right _ hst)
  | initNil => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨rfl, h.2⟩, hs.2⟩
  | @initStore b ty steps i path e k a stk m off sty hi hsub =>
    obtain ⟨⟨P, hP, h₁, h⟩, hf⟩ := hs
    refine ⟨⟨P, hP, .src (.inl ?_), trivial, fun st hst => h.1 st (List.mem_of_mem_eraseIdx hst), h.2⟩, hf⟩
    have := h.1 _ (List.mem_of_getElem? hi)
    simp only [Typed1.initStep] at this
    have hT' : (actY P a).T = Target.x86_64_linux := rfl
    have hP' : (actY P a).P = P := rfl
    rw [hT', hP'] at this
    rw [comps_of_unit hP] at hsub
    simp only [srcL] at hsub
    rw [hsub] at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.2
  | initZero hi _ _ _ _ _ =>
    exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨rfl, fun st hst => h.1 st (List.mem_of_mem_eraseIdx hst), h.2⟩, hs.2⟩
  | iteS =>
    exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => have h' := stmt_ite h₁; ⟨.src (.inl h'.1), ⟨h'.2.1, h'.2.2⟩, h⟩, hs.2⟩
  | whileS =>
    exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => have h' := stmt_while h₁; ⟨.src (.inl h'.1), h', h⟩, hs.2⟩
  | doS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨(stmt_doWhile h₁).2.2, h₁, h⟩, hs.2⟩
  | forS => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨.src (.inl ((stmt_for h₁).1 _ rfl).1), h₁, h⟩, hs.2⟩
  | forNone => exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => ⟨(stmt_for h₁).2.2, h₁, h⟩, hs.2⟩
  | breakS hb => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨rfl, typedK_breakOut hb h⟩, hs.2⟩
  | continueS hb => exact ⟨hs.1.mono fun _ _ ⟨_, h⟩ => ⟨rfl, typedK_continueAt hb h⟩, hs.2⟩
  | switchS | labelS | caseS | defaultS | gotoLeave | gotoS =>
    obtain ⟨⟨_, _, h, _⟩, _⟩ := hs; simp [Typed1.stmt] at h
  | gotoUB | switchEnterUB | switchUB => trivial
  | nullSwitch => obtain ⟨⟨_, _, _, h⟩, _⟩ := hs; exact h.elim
  | switchV | switchSkip => obtain ⟨⟨_, _, _, h, _⟩, _⟩ := hs; exact h.elim
  | retNone => exact hs.2
  | retSome =>
    exact ⟨hs.1.mono fun _ _ ⟨h₁, h⟩ => by
      have h₂ := h₁
      simp only [Typed1.stmt, Bool.and_eq_true] at h₁
      exact ⟨.src (.inl h₁.1.1), fun _ he => by cases he; exact h₂, h⟩, hs.2⟩
  | exprStep _ hp hr => exact TInv.rstep hs ⟨_, _, hp, hr⟩
  | exprUB | exprUBSome | exprConflictUB | callUB => trivial
  | call _ hc =>
    cases hc with
    | internal hp _ _ _ _ _ _ hdef _ _ _ hb =>
      have hsame := bindParams_same hb
      refine ⟨ActT.congr (tinv_entry hT hdef rfl rfl rfl _) hsame, typedF_cons ?_ hs.2⟩
      exact ExprT.plug hs.1 hp (hr := fun _ => .hole) (fun _ h => nomatch h)
    | external hp =>
      exact typedF_cons (ExprT.plug hs.1 hp (hr := fun _ => .hole) (fun _ h => nomatch h)) hs.2
  | discardV | discardL => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨rfl, h⟩, hs.2⟩
  | @iteV v fp t e =>
    exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨by split <;> first | exact hc.1 | exact hc.2, h⟩, hs.2⟩
  | whileV =>
    split
    · exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨hc.2.2, hc.1, hc.2.1, hc.2.2, h⟩, hs.2⟩
    · exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨rfl, h⟩, hs.2⟩
  | doV =>
    split
    · exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨hc, h⟩, hs.2⟩
    · exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨rfl, h⟩, hs.2⟩
  | forV =>
    split
    · exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨(stmt_for hc).2.2, hc, h⟩, hs.2⟩
    · exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨rfl, h⟩, hs.2⟩
  | forStepV => exact ⟨hs.1.mono fun _ _ ⟨_, hc, h⟩ => ⟨hc, h⟩, hs.2⟩
  | condUB | retMissingUB | initUB => trivial
  | retV => exact hs.2
  | initV => exact ⟨hs.1.mono fun _ _ ⟨_, _, h⟩ => ⟨rfl, h⟩, hs.2⟩
  | retInternal _ hp =>
    exact ⟨ExprT.plug (hs (.internal _ _ _ _) List.mem_cons_self) hp (hr := fun _ => .val) (fun _ h => nomatch h),
      fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | retIndetUB | retOutUB => trivial
  | retOut => exact typedF_recordEv hs _
  | extRet _ _ _ hp =>
    exact ⟨ExprT.plug (hs (.pending _ _ _ _ _ _ _ _) List.mem_cons_self) hp (hr := fun _ => .val) (fun _ h => nomatch h),
      fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | callIn _ ht _ _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact ⟨ActT.congr (tinv_entry hT hdef rfl rfl rfl _) (bindParams_same hb), typedF_recordEv hs _⟩
  | callInUB | exit | abort | envBad => trivial
  | envIdle => exact hs
  | @envStep f args hist rt e c k a stk m ops m₁ =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hs (.pending f args hist rt e c k a) List.mem_cons_self
    · exact hs g (List.mem_cons_of_mem _ hg)

end VerifiedCC.Proof.Lower
