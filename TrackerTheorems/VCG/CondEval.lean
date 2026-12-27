/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallCond
import TrackerTheorems.Logic.Nodes

/-!
# Integer expressions with conditionals, evaluated

lvcc's rules evaluate pure expressions (`pureVal`, `exec_PE`), and a
conditional `c ? t : e` as a whole condition or returned value
(`condVal`: `exec_whileC`, `exec_iteC`, `exec_forC`, `exec_retC`), as a
call's argument with pure integer branches (`exec_call1Cond`, which
reaches the call ready to be made), as a pointer-valued conditional
(`exec_condP`, its evaluation), or as the whole right side of an
assignment (`exec_asgCondStmt`).
nauty's `FIRSTBITNZ` (table version) is a tree of conditionals of depth 3
whose leaves are pure, and `nextelement` returns it, alone or as the right
operand of `+`. This file adds integer arithmetic over conditional
expressions: the arm evaluated (C17 6.5.15p4), the conditional's type
(6.5.15p5), and the arithmetic over it, the outer operator keeping its
own conversion rules (the usual arithmetic conversions for `+`, 6.5.6p4;
the integer promotions only for a shift, 6.5.7p3).

`CS X m z r`: `r` is an integer expression partly evaluated in `m` whose
value is `z`. It is built from pure parts (`PE`), conditionals with a pure
condition whose picked branch is again such an expression, and integer
arithmetic over such expressions. Every execution from it, under a
continuation that is not an `asm` operand's (`NotAsm`), reaches the
value `z` silently, the memory unchanged (`exec_CS`). Only the picked branch
of a conditional is ever evaluated (C17 6.5.15p4), so nothing is asked of
the other. `exec_retCS` is `return e` for such an `e`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **An integer expression of pure parts, conditionals and arithmetic, as
it is evaluated in `m`**, of value `z` (module documentation). -/
inductive CS (X : Ctx) (m : Mem) : Int → RExpr → Prop
  | pe {e r z} : PE X m e r → pureVal X m e = some z → CS X m z r
  | csrc {c t e : Ast.Expr} {ty cat loc z x} : pureVal X m c = some x → (∃ k, ty.ty = .int k) →
      CS X m z (.src (if x != 0 then t else e)) → CS X m z (.src (.mk (.cond c t e) ty cat loc))
  | ccnd {c t e : Ast.Expr} {ty k z x} : PE X m c k → pureVal X m c = some x → (∃ k, ty.ty = .int k) →
      CS X m z (.src (if x != 0 then t else e)) → CS X m z (.op (.cond c t e) ty [k])
  | cbr {c t e : Ast.Expr} {ty fp k z} : Reads fp → (∃ k, ty.ty = .int k) → CS X m z k →
      CS X m z (.seqd (.cond c t e) ty fp k)
  | asrc {o kd} {a b : Ast.Expr} {fe ty cat loc z x y sg w} : arithIntOf kd = some (sg, w) →
      CS X m x (.src a) → CS X m y (.src b) → intArith o sg w x y = some z →
      CS X m z (.src (.mk (.arith o kd a b fe) ty cat loc))
  | aop {o kd} {a b : Ast.Expr} {fe ty ka kb x y z sg w} : arithIntOf kd = some (sg, w) →
      CS X m x ka → CS X m y kb → intArith o sg w x y = some z →
      CS X m z (.op (.arith o kd a b fe) ty [ka, kb])
  | val {z fp} : Reads fp → CS X m z (.val (.int z) fp)

section
variable {X : Ctx} {m m' : Mem} {z : Int} {r : RExpr}

theorem CS.not_pend (h : CS X m z r) : ∀ st r', r ≠ .pend st r' := by
  intro st r' he; subst he
  cases h with
  | pe hp _ => exact hp.not_pend
  | _ => skip

theorem CS.not_loc (h : CS X m z r) : ∀ p fp, r ≠ .loc p fp := by
  intro p fp he; subst he
  cases h with
  | pe hp hv => exact hp.not_loc (by simp [hv])

theorem CS.done {fp : Footprint} (h : CS X m z r) (hd : r.done = some fp) : r = .val (.int z) fp ∧ Reads fp := by
  cases h with
  | pe hp hv =>
    obtain ⟨v, fp', hv', hf, rfl⟩ := hp.done_val (by simp [hd]) (by simp [hv])
    rw [hv] at hv'; cases hv'
    simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem CS.val_int (h : CS X m z r) : ∀ v f, r = .val v f → ∃ x, v = .int x := by
  rintro v f rfl
  obtain ⟨he, -⟩ := h.done (fp := f) rfl
  cases he; exact ⟨_, rfl⟩

theorem CS.reads (h : CS X m z r) : Reads r.touched := by
  induction h with
  | pe hp _ => exact hp.reads
  | csrc => exact reads_nil
  | ccnd hk => simpa [RExpr.touched, touchedList] using hk.reads
  | cbr hf _ _ ih => simpa [RExpr.touched] using reads_append hf ih
  | asrc => exact reads_nil
  | aop _ _ _ _ ih₁ ih₂ => simpa [RExpr.touched, touchedList] using reads_append ih₁ ih₂
  | val hf => exact hf

theorem CS.not_src_stmtExpr {e : Ast.Expr} (h : CS X m z (.src e)) :
    ∀ xs body v ty cat loc, e ≠ .mk (.stmtExpr xs body v) ty cat loc := by
  intro xs body v ty cat loc he; subst he
  cases h with
  | pe hp _ => exact hp.not_src_stmtExpr

end

/-! ### Redexes -/

section
variable {L : Linked} {a : Act} {m : Mem}

/-- The arithmetic node over two operands of `CS`, inert. -/
theorem inert_aop {o : ArithOp} {kd : ArithKind} {e₁ e₂ : Ast.Expr} {fe : Bool} {ty : QualType} {ka kb : RExpr}
    {x y z : Int} {sg : Bool} {w : Nat} (hk : arithIntOf kd = some (sg, w)) (ha : CS ⟨L, a⟩ m x ka)
    (hb : CS ⟨L, a⟩ m y kb) (hz : intArith o sg w x y = some z) :
    Inert L a m (.op (.arith o kd e₁ e₂ fe) ty [ka, kb]) :=
  inert_arith_int hk ha.not_pend hb.not_pend fun f₁ f₂ hd₁ hd₂ => by
    obtain ⟨rfl, hf₁⟩ := ha.done hd₁
    obtain ⟨rfl, hf₂⟩ := hb.done hd₂
    exact ⟨_, _, _, rfl, rfl, noConflict_reads (by simp [hf₁, hf₂]), hz⟩

theorem CS.inert {z : Int} {r : RExpr} (h : CS ⟨L, a⟩ m z r) :
    ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀ := by
  induction h with
  | pe hp _ => intro r₀ x r' hpl; obtain ⟨e₀, he₀, -⟩ := plug_PE hpl hp; exact he₀.inert
  | csrc => intro r₀ x r' hpl; obtain ⟨rfl, -⟩ := plug_src hpl; exact inert_src (by intros; simp)
  | ccnd hk hx _ _ _ =>
    intro r₀ x r' hpl
    rcases plug_single hpl with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_cond_op (fun st r he => by subst he; exact hk.not_pend) (hk.int_of_pureVal hx)
        (fun p fp he => by subst he; exact hk.not_loc (by simp [hx]))
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert
  | cbr _ _ hk ih =>
    intro r₀ x r' hpl
    rcases plug_seqd_inv hpl with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_cond_seqd hk.not_pend hk.not_loc
    · exact ih _ _ _ hp'
  | asrc => intro r₀ x r' hpl; obtain ⟨rfl, -⟩ := plug_src hpl; exact inert_src (by intros; simp)
  | aop hk ha hb hz iha ihb =>
    intro r₀ x r' hpl
    rcases plug_pair hpl with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_aop hk ha hb hz
    · exact iha _ _ _ hp'
    · exact ihb _ _ _ hp'
  | val => intro r₀ x r' hpl; obtain ⟨rfl, -⟩ := plug_val hpl; exact inert_val

theorem CS.inertRet {z : Int} {r : RExpr} (h : CS ⟨L, a⟩ m z r) :
    ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀ := by
  induction h with
  | pe hp _ => intro r₀ x r' hpl; obtain ⟨e₀, he₀⟩ := plugRet_PE hpl hp; exact he₀.inert
  | csrc => intro r₀ x r' hpl; obtain ⟨rfl, -⟩ := plugRet_src hpl; exact inert_src (by intros; simp)
  | ccnd hk hx _ _ _ =>
    intro r₀ x r' hpl
    rcases plugRet_single hpl with rfl | ⟨_, hp'⟩
    · exact inert_cond_op (fun st r he => by subst he; exact hk.not_pend) (hk.int_of_pureVal hx)
        (fun p fp he => by subst he; exact hk.not_loc (by simp [hx]))
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert
  | cbr _ _ hk ih =>
    intro r₀ x r' hpl
    rcases plugRet_seqd_inv hpl with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_cond_seqd hk.not_pend hk.not_loc
    · exact ih _ _ _ hp'
  | asrc => intro r₀ x r' hpl; obtain ⟨rfl, -⟩ := plugRet_src hpl; exact inert_src (by intros; simp)
  | aop hk ha hb hz iha ihb =>
    intro r₀ x r' hpl
    rcases plugRet_pair hpl with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_aop hk ha hb hz
    · exact iha _ _ _ hp'
    · exact ihb _ _ _ hp'
  | val => intro r₀ x r' hpl; obtain ⟨rfl, -⟩ := plugRet_val hpl; exact inert_val

end

/-! ### Steps -/

section
variable {X : Ctx} {m m' : Mem}

theorem CS.step {z : Int} {r : RExpr} (h : CS X m z r) :
    ∀ {r₀ x r' : RExpr}, Plug r r₀ x r' → Red X r₀ m x m' → m' = m ∧ CS X m z r' ∧ μ r' < μ r := by
  induction h with
  | pe hp hv =>
    intro r₀ x r' hpl hr
    obtain ⟨rfl, hp', hlt⟩ := pe_plug_red hp hpl hr
    exact ⟨rfl, .pe hp' hv, hlt⟩
  | @csrc c t e ty cat loc z x hc hty hb _ =>
    intro r₀ x' r' hpl hr
    obtain ⟨rfl, rfl⟩ := plug_src hpl
    obtain ⟨rfl, rfl⟩ := red_cond_src hr
    exact ⟨rfl, .ccnd (.src (good_of_pureVal hc)) hc hty hb, by simp [μ, μl, esz]⟩
  | @ccnd c t e ty k z x hk hc hty hb _ =>
    intro r₀ x' r' hpl hr
    rcases plug_single hpl with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp, bb, rfl, hbb, rfl, rfl⟩ := red_cond_op (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨y, f, hy, hf, he⟩ := hk.done_val (by simp [RExpr.done]) (by simp [hc])
      cases he; rw [hc] at hy; cases hy
      simp only [truth, Option.some.injEq] at hbb; subst hbb
      refine ⟨rfl, .cbr (reads_settle hf) hty hb, ?_⟩
      have hb' : ∀ b : Bool, esz (if b = true then t else e) ≤ esz t + esz e := by
        intro b; split <;> omega
      have := hb' (x != 0)
      simp only [μ, μl] at this ⊢; omega
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .ccnd hk' hc hty hb, by simp only [μ, μl]; omega⟩
  | @cbr c t e ty fp k z hf hty hk ih =>
    intro r₀ x' r' hpl hr
    rcases plug_seqd_inv hpl with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp', g, rfl, hg, rfl, rfl⟩ := red_cond_seqd hk.not_pend hr
      obtain ⟨he, hf'⟩ := hk.done (fp := fp') rfl
      cases he
      obtain ⟨ki, hki⟩ := hty
      rw [hki] at hg
      rcases hg with ⟨ha, -⟩ | ⟨-, rfl⟩
      · exact absurd ha not_arrIn_int
      · exact ⟨rfl, .val (by simpa using reads_append hf hf'), by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := ih hp₁ hr
      exact ⟨rfl, .cbr hf hty hk', by simp only [μ]; omega⟩
  | @asrc o kd a b fe ty cat loc z x y sg w hkd ha hb hz _ _ =>
    intro r₀ x' r' hpl hr
    obtain ⟨rfl, rfl⟩ := plug_src hpl
    obtain ⟨rfl, rfl⟩ := red_arith_src hr
    exact ⟨rfl, .aop hkd ha hb hz, by simp [μ, μl, esz]⟩
  | @aop o kd a b fe ty ka kb x y z sg w hkd ha hb hz iha ihb =>
    intro r₀ x' r' hpl hr
    rcases plug_pair hpl with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨x₁, f₁, y₁, f₂, z', rfl, rfl, hz', rfl, rfl⟩ :=
        red_arith_int hkd ha.not_pend hb.not_pend ha.val_int hb.val_int hr
      obtain ⟨he₁, hf₁⟩ := ha.done (fp := f₁) rfl
      obtain ⟨he₂, hf₂⟩ := hb.done (fp := f₂) rfl
      cases he₁; cases he₂
      rw [hz] at hz'; cases hz'
      exact ⟨rfl, .val (reads_append hf₁ hf₂), by simp [μ]⟩
    · obtain ⟨rfl, ha', hlt⟩ := iha hp₁ hr
      exact ⟨rfl, .aop hkd ha' hb hz, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, hb', hlt⟩ := ihb hp₁ hr
      exact ⟨rfl, .aop hkd ha hb' hz, by simp only [μ, μl]; omega⟩
  | val =>
    intro r₀ x' r' hpl hr
    obtain ⟨rfl, rfl⟩ := plug_val hpl
    cases hr

theorem CS.progress {z : Int} {r : RExpr} (h : CS X m z r) (hd : r.done = none) :
    ∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  induction h with
  | pe hp _ =>
    obtain ⟨r₀, x, r', hpl, ⟨e₀, he₀⟩, hr⟩ := exists_red hp hd
    exact ⟨r₀, x, r', hpl, he₀.not_builtin, hr⟩
  | csrc => exact ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @ccnd c t e ty k z x hk hc =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x', k', hpl, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x', _, .kid (i := 0) rfl hpl, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, fp, -, -, rfl⟩ := hk.done_val (by simp [hdk]) (by simp [hc])
      exact ⟨_, _, _, .here, rfl, .condL (b := y != 0) rfl⟩
  | @cbr c t e ty fp k z hf hty hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x', k', hpl, hb, hr⟩ := ih hdk
      exact ⟨r₀, x', _, .seqd hpl, hb, hr⟩
    | some _ =>
      obtain ⟨rfl, -⟩ := hk.done hdk
      obtain ⟨ki, hki⟩ := hty
      exact ⟨_, _, _, .here, rfl, .valR (.inl ⟨c, t, e, rfl⟩) (.inr ⟨(fun ha => by rw [hki] at ha; cases ha), rfl⟩)⟩
  | asrc => exact ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @aop o kd a b fe ty ka kb x y z sg w hkd ha hb hz iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x', k', hpl, hbi, hr⟩ := iha hda
      exact ⟨r₀, x', _, .kid (i := 0) rfl hpl, hbi, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x', k', hpl, hbi, hr⟩ := ihb hdb
        exact ⟨r₀, x', _, .kid (i := 1) rfl hpl, hbi, hr⟩
      | some fb =>
        obtain ⟨rfl, hfa⟩ := ha.done hda
        obtain ⟨rfl, hfb⟩ := hb.done hdb
        exact ⟨_, _, _, .here, rfl, .arith hkd (noConflict_reads (by simp [hfa, hfb])) hz⟩
  | val => simp [RExpr.done] at hd

end

/-! ### Execution -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {c : ExprCont} {k : Cont}
  {stk : List Frame}

/-- **An expression of `CS` evaluates silently to its value**, the memory
unchanged, under a continuation `c` that is not an `asm` operand's. -/
theorem exec_CS (hc : NotAsm c) {z : Int} :
    ∀ r, CS ⟨L, a⟩ m z r → Exec L E log (fun s => ∃ fp, s = .expr (.val (.int z) fp) c k a stk m)
      (.expr r c k a stk m) := by
  intro r
  induction hw : μ r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro h
    cases hd : r.done with
    | some fp => obtain ⟨rfl, -⟩ := h.done hd; exact .done ⟨fp, rfl⟩
    | none =>
      have hnc := not_exprConflict_of_reads h.reads
      obtain ⟨r₀, x, r', hpl, hb, hr⟩ := h.progress hd
      refine .step (step_of_red hnc hb hpl hr)
        (fun l s hs => (step_inert h.inert h.inertRet hnc hd hc hs).1) fun s hs => ?_
      obtain ⟨-, r₀, x, r', m', hpl', hr', rfl⟩ := step_inert h.inert h.inertRet hnc hd hc hs
      obtain ⟨rfl, h', hlt⟩ := h.step hpl' hr'
      exact ih _ (hw ▸ hlt) r' rfl h'

variable {Q : State → Prop}

/-- **`return e`** of an expression of `CS`. -/
theorem exec_retCS {e : Ast.Expr} {z : Int} (h : CS ⟨L, a⟩ m z (.src e))
    (hk : Exec L E log Q (.ret (.int z) k a stk m)) : Exec L E log Q (.stmt (.ret (some e)) k a stk m) := by
  refine only_retSome.exec <| (exec_CS notAsm_ret _ h).bind ?_
  rintro _ ⟨fp, rfl⟩
  exact only_retV.exec hk

end

/-! ### Building `CS` from a source -/

section
variable {X : Ctx} {m : Mem}

theorem CS.pure {e : Ast.Expr} {z : Int} (h : pureVal X m e = some z) : CS X m z (.src e) :=
  .pe (.src (good_of_pureVal h)) h

theorem CS.cond {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {z x : Int}
    (hc : pureVal X m c = some x) (hty : ∃ k, ty.ty = .int k) (ht : x ≠ 0 → CS X m z (.src t))
    (he : x = 0 → CS X m z (.src e)) : CS X m z (.src (.mk (.cond c t e) ty cat loc)) := by
  refine .csrc hc hty ?_
  by_cases hx : x = 0
  · simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact he hx
  · have : (x != 0) = true := by simpa using hx
    simp only [this, ↓reduceIte]; exact ht hx

end

end VerifiedCC.Logic.VCG
