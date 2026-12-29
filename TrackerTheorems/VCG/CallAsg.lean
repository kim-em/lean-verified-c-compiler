/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallStmt
import TrackerTheorems.Logic.CallValR

/-!
# `x = f(e₁, …, eₙ)`

The assignment of a call (`callGE`, through a designator `FnG` accepts) of a callee
with a specification to an integer variable `x` whose object is the cell
`b` (`AsgVar`, in the memory of the call and in every memory the callee
may return in). The assignment's operands are unsequenced (C17 6.5.16p3):
the call may be made before or after `x` is designated.

* Before the call (`AsgPre`): the source, or the node with `x` partly
  evaluated (`PE`) and the call as it is evaluated (`CallG`). Every
  execution enters the callee, the caller's expression the node with a
  hole where the call was (`exec_asgEnter`).
* After the return of the integer `z` (`AsgPost`): the node with the
  value, or the pending store. Every execution stores `z` in the cell of
  the memory `M` of the return (`storeMem M b n z`) and the assignment's
  value is `z` (`exec_asgFinish`).

`exec_asgCallG` composes them with a silent callee, `reach_asgCallG` with
an open one; `exec_asgCallGStmt` and `reach_asgCallGStmt` are the
statements. As for lvcc's `exec_asgCallV`, the right operand is the bare
call, with no conversion in the AST.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable (X : Ctx) (m : Mem) (lhs f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (tyg : QualType)
  (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (ty : QualType) (cat : ValueCat) (loc : SrcPos)

/-- The assignment `x = f(…)`. -/
abbrev asgGE : Ast.Expr := .mk (.assign lhs (callGE f es fty gen tyg catg lg)) ty cat loc

/-- **The assignment before the call** (module documentation). -/
inductive AsgPre : RExpr → Prop
  | src : AsgPre (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc))
  | node {kl kr} : PE X m lhs kl → CallG X m f es fty gen tyg catg lg bg kr →
      AsgPre (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr])

variable (b n : Nat) (z : Int)

/-- **The assignment after the return of `z`** (module documentation). -/
inductive AsgPost : RExpr → Prop
  | node {kl fp} : PE X m lhs kl → Reads fp →
      AsgPost (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp])
  | pend {fp} : AsgPost (.pend (asgPend b n z) (.val (.int z) fp))
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {u : Nat} {sym : String}
  {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}
  {lhs f : Ast.Expr} {gen : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {bx n : Nat} {sg : Bool} {al : Nat} {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}

theorem CallG.rhsV {X : Ctx} {m : Mem} {k : RExpr} (h : CallG X m f es fty gen tyg catg lg bg k) (z : Int) :
    RhsV z k := by
  refine ⟨fun st e he => ?_, fun fp hf => by simp [h.done] at hf⟩
  cases h <;> cases he

/-- The ready calls of the assignment `x = f(…)` as it is evaluated are
the call of `bg` (`Callee.enter`'s `hpos`). -/
theorem asg_pos {m : Mem} {kl kr : RExpr} (hpe : PE ⟨L, a⟩ m lhs kl)
    (hop : CallG ⟨L, a⟩ m f es fty gen tyg catg lg bg kr) (hv : argVals ⟨L, a⟩ m es.toList = some vs) :
    ∀ fn args fty' gen' ty' kids x e', Plug (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr])
      (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn'' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn'' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
  · cases he
  · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
  · exact hop.pos hv _ _ _ _ _ _ _ _ hp₁ hkd

/-- After the call returned, the assignment has no call node. -/
theorem asgVal_noCall {m : Mem} {kl : RExpr} {w : Val} {fp : Footprint} (hpe : PE ⟨L, a⟩ m lhs kl)
    {fn args fty' gen' ty' kids x e'} (hp : Plug (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val w fp])
      (.op (.call fn args fty' gen') ty' kids) x e') : False := by
  rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
  · cases he
  · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
  · cases (plug_val hp₁).1

/-- **The assignment enters the callee**: from `m₀`, `x` an integer
variable whose cell is `bx`, the designator evaluating to `bg` and the
arguments to `vs`, every execution reaches the callee's entry, the
caller's expression the node with `x` partly evaluated and a hole. -/
theorem exec_asgEnter (hc : NotAsm c) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f))
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ kl fp, PE ⟨L, a⟩ m₀ lhs kl ∧ Reads fp ∧
        s = entryState L u d b m₀ vs (.internal (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty
          [kl, .hole fp]) c kk a :: stk))
      (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀) := by
  have hgood : Good ⟨L, a⟩ m₀ lhs := by
    obtain ⟨r, t, l, he, hb, -⟩ := hlv.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  refine exec_callsP (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => M = m₀ ∧ AsgPre ⟨L, a⟩ M lhs f es fty gen tyg catg lg bg ty cat loc k) μa hc ?_ ?_ ?_ ?_ ?_ m₀ _
    ⟨rfl, .src⟩
  · rintro M k ⟨rfl, h⟩ hd
    cases h <;> simp [RExpr.done] at hd
  · rintro M k ⟨rfl, h⟩ hd
    cases h with
    | src =>
      have hrd : Redexes L a M (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) := .src (by intros; simp)
      refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => by cases (plug_src hp).1), hrd.plug, hrd.plugRet,
        not_exprConflict_src, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hrd : Redexes L a M (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
        .op (.inl (hlv.inert_node hpe (hop.rhsV 0))) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hop.redexes)
      refine ⟨preOK_of_pos hk.fn (asg_pos hpe hop hv), hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads), ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hop.call_pos hv hp₁ hkd'
        obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf
          (.kid (i := 1) (n := .assign lhs (callGE f es fty gen tyg catg lg)) (ty := ty) (kids := [kl, _]) rfl
            (Plug.here (r' := .hole []))) hav
        exact ⟨none, s, hs'⟩
  · rintro M k ⟨rfl, h⟩ hd
    cases h with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hpe hop =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        rcases hop.progress hv with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
        · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
        · obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf
            (.kid (i := 1) (n := .assign lhs (callGE f es fty gen tyg catg lg)) (ty := ty) (kids := [kl, _]) rfl
              (Plug.here (r' := .hole []))) hav
          have hro := hop.rmwOpen
          simp only [RExpr.rmwOpen, heldRead, rmwOpenList, Bool.false_or] at hro
          exact ⟨s, .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hro])⟩
  · rintro M k ⟨rfl, h⟩ hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨⟨rfl, .node (.src hgood) .src⟩, by simp [μa, μ, μl, esz]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hop =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · have := red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) (hop.rhsV 0).1 hred
        simp [hop.done] at this
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨⟨rfl, .node hpe' hop⟩, by simp only [μa, μl]; omega⟩
      · obtain ⟨rfl, hc', hlt⟩ := hop.step hfs hv hp' hin hred
        exact ⟨⟨rfl, .node hpe hc'⟩, by simp only [μa, μl] at hlt ⊢; omega⟩
  · rintro M k ⟨rfl, h⟩ hd l' s hcs'
    cases h with
    | src =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hpos : ∀ fn args fty' gen' ty' kids y e', Plug (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr])
          (.op (.call fn args fty' gen') ty' kids) y e' → (∀ kd ∈ kids, kd.done.isSome) →
          ∃ fn' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧ RExpr.op (.call fn args fty' gen') ty' kids =
            .op (.call fn' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
        intro fn args fty' gen' ty' kids y e' hp hkd'
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hop.call_pos hv hp₁ hkd'
          rcases readyG_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
          · exact ⟨_, _, _, fpf, kas, hrf, hav, he⟩
          · cases he
      obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ := hk.callee.enter hk.fit hk.fn hpos hcs'
      refine ⟨rfl, .done (.inl ⟨kl, f', hpe, hfr, ?_⟩)⟩
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, fpf', kas', -, hav', rfl⟩ := hop.call_pos hv hp₁ (fun kd hkd => by
          simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd)
        rcases readyG_plug hav' hp₁ with ⟨-, rfl⟩ | ⟨_, _, he⟩
        · rfl
        · cases he

/-- **The assignment enters the callee**, in the open semantics under an
invariant `I` kept by a change of no memory (`exec_asgEnter`). The cut
at the entry gives no `I` there; the open assignment rule establishes it. -/
theorem reach_asgEnter {I W : State × List Event → Prop} {K : BlockId → Prop} (hc : NotAsm c) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f))
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hIK : IKeep I K)
    (hI : I (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log)) :
    Reach (openLTS L E) I W (fun c' => ∃ kl fp, PE ⟨L, a⟩ m₀ lhs kl ∧ Reads fp ∧
        c' = (entryState L u d b m₀ vs (.internal (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty
          [kl, .hole fp]) c kk a :: stk), log))
      (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log) := by
  have hgood : Good ⟨L, a⟩ m₀ lhs := by
    obtain ⟨r, t, l, he, hb, -⟩ := hlv.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => M = m₀ ∧ AsgPre ⟨L, a⟩ M lhs f es fty gen tyg catg lg bg ty cat loc k) μa hc ?_ ?_ ?_ ?_ ?_ ?_ m₀ _
    ⟨rfl, .src⟩
  · rintro M k ⟨rfl, -⟩
    exact hIK.same rfl rfl hI
  · rintro M k ⟨rfl, h⟩ hd
    cases h <;> simp [RExpr.done] at hd
  · rintro M k ⟨rfl, h⟩ hd
    cases h with
    | src =>
      have hrd : Redexes L a M (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) := .src (by intros; simp)
      refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => by cases (plug_src hp).1), hrd.plug, hrd.plugRet,
        not_exprConflict_src, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hrd : Redexes L a M (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
        .op (.inl (hlv.inert_node hpe (hop.rhsV 0))) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hop.redexes)
      refine ⟨preOK_of_pos hk.fn (asg_pos hpe hop hv), hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads), ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hop.call_pos hv hp₁ hkd'
        obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf
          (.kid (i := 1) (n := .assign lhs (callGE f es fty gen tyg catg lg)) (ty := ty) (kids := [kl, _]) rfl
            (Plug.here (r' := .hole []))) hav
        exact ⟨none, s, hs'⟩
  · rintro M k ⟨rfl, h⟩ hd
    cases h with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hpe hop =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        rcases hop.progress hv with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
        · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
        · obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf
            (.kid (i := 1) (n := .assign lhs (callGE f es fty gen tyg catg lg)) (ty := ty) (kids := [kl, _]) rfl
              (Plug.here (r' := .hole []))) hav
          have hro := hop.rmwOpen
          simp only [RExpr.rmwOpen, heldRead, rmwOpenList, Bool.false_or] at hro
          exact ⟨s, .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hro])⟩
  · rintro M k ⟨rfl, h⟩ hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨⟨rfl, .node (.src hgood) .src⟩, by simp [μa, μ, μl, esz]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hop =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · have := red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) (hop.rhsV 0).1 hred
        simp [hop.done] at this
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨⟨rfl, .node hpe' hop⟩, by simp only [μa, μl]; omega⟩
      · obtain ⟨rfl, hc', hlt⟩ := hop.step hfs hv hp' hin hred
        exact ⟨⟨rfl, .node hpe hc'⟩, by simp only [μa, μl] at hlt ⊢; omega⟩
  · rintro M k ⟨rfl, h⟩ hd l' s hcs'
    cases h with
    | src =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hpos : ∀ fn args fty' gen' ty' kids y e', Plug (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr])
          (.op (.call fn args fty' gen') ty' kids) y e' → (∀ kd ∈ kids, kd.done.isSome) →
          ∃ fn' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧ RExpr.op (.call fn args fty' gen') ty' kids =
            .op (.call fn' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
        intro fn args fty' gen' ty' kids y e' hp hkd'
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hop.call_pos hv hp₁ hkd'
          rcases readyG_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
          · exact ⟨_, _, _, fpf, kas, hrf, hav, he⟩
          · cases he
      obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ := hk.callee.enter hk.fit hk.fn hpos hcs'
      refine ⟨rfl, .done (.inl ⟨kl, f', hpe, hfr, ?_⟩)⟩
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, fpf', kas', -, hav', rfl⟩ := hop.call_pos hv hp₁ (fun kd hkd => by
          simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd)
        rcases readyG_plug hav' hp₁ with ⟨-, rfl⟩ | ⟨_, _, he⟩
        · rfl
        · cases he

/-- **The assignment, after the call returned `z`, stores it**: from the
memory `M` of the return, in which `x` is still the cell `bx`, every
execution stores `z` there, the assignment's value `z`. -/
theorem exec_asgFinish {z : Int} {M : Mem} (hc : NotAsm c) (hlv : AsgVar ⟨L, a⟩ M lhs bx n sg al) {kl : RExpr}
    {fp : Footprint} (hpe : PE ⟨L, a⟩ M lhs kl) (hfp : Reads fp) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.int z) fp) c kk a stk (storeMem M bx n z))
      (.expr (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp]) c kk a stk M) := by
  have hrv : ∀ fp, Reads fp → RhsV z (.val (.int z) fp) := fun fp hf =>
    ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩
  refine exec_callsP (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => (M' = M ∧ AsgPost ⟨L, a⟩ M lhs f es fty gen tyg catg lg ty bx n z k) ∨
      (M' = storeMem M bx n z ∧ ∃ fp, k = .val (.int z) fp)) μa hc ?_ ?_ ?_ ?_ ?_ M _
    (.inl ⟨rfl, .node hpe hfp⟩)
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h <;> simp [RExpr.done] at hd
    · exact .done ⟨_, rfl⟩
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h with
      | @node kl fp' hpe' hfp' =>
        have hrd : Redexes L a M' (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp']) :=
          .op (.inl (hlv.inert_node hpe' (hrv fp' hfp'))) (fun k hk' => by
            simp at hk'; rcases hk' with rfl | rfl
            · exact .pe hpe'
            · exact .val)
        refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => asgVal_noCall hpe' hp), hrd.plug, hrd.plugRet,
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe'.reads hfp'), ?_⟩
        intro fn args fty' gen' ty' kids y e' hp
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe'; cases he₀
        · cases (plug_val hp₁).1
      | @pend fp' =>
        have hpi : Inert L a M' (.pend (asgPend bx n z) (.val (.int z) fp')) := hlv.asg.inert_pend
        refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => by cases hp with | pend hp' => cases (plug_val hp').1),
          fun r₀ y r' hp => ?_, fun r₀ y r' hp => ?_, not_exprConflict_pend, ?_⟩
        · cases hp with
          | here => exact .inl hpi
          | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
        · cases hp with
          | here => exact .inl hpi
          | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
        · intro fn args fty' gen' ty' kids y e' hp
          cases hp with
          | pend hp' => cases (plug_val hp').1
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h with
      | @node kl fp' hpe' hfp' =>
        have hnc : ¬ ExprConflict (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp']) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe'.reads hfp')
        cases hdl : kl.done with
        | none =>
          obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe' hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          obtain ⟨r', m'', hred⟩ := hlv.red_exists (ty := ty) hpe' (hrv fp' hfp') (by simp [hdl]) (by simp [RExpr.done])
            hlv.cell
          exact step_of_red hnc rfl .here hred
      | pend =>
        obtain ⟨blk, hb, hokc⟩ := hlv.cell
        exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hokc.2.1)
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd r₀ y r' m' hp hin hred
    · cases h with
      | @node kl fp' hpe' hfp' =>
        rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · rcases hlv.red_node hpe' (hrv fp' hfp') hred with ⟨fp'', rfl, rfl⟩ | ⟨fp'', rfl, rfl⟩
          · exact ⟨.inr ⟨rfl, _, rfl⟩, by simp [μa, μ, μl]⟩
          · exact ⟨.inl ⟨rfl, .pend⟩, by simp [μa, μl]⟩
        · obtain ⟨rfl, hpe'', hlt⟩ := pe_plug_red hpe' hp' hred
          exact ⟨.inl ⟨rfl, .node hpe'' hfp'⟩, by simp only [μa, μl]; omega⟩
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | pend =>
        cases hp with
        | here =>
          obtain ⟨rfl, rfl⟩ := hlv.asg.red_pend hlv.cell rfl hred
          exact ⟨.inr ⟨rfl, _, rfl⟩, by simp [μa, μ]⟩
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd l' s hcs'
    · exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases h with
      | @node kl fp' hpe' hfp' =>
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe'; cases he₀
        · cases (plug_val hp₁).1
      | pend =>
        cases hp with
        | pend hp' => cases (plug_val hp').1
    · simp [RExpr.done] at hd

/-- **The assignment stores the value returned**, into a block not
protected, under an invariant `I` kept by that store (`exec_asgFinish`). -/
theorem reach_asgFinish {I W : State × List Event → Prop} {K : BlockId → Prop} {z : Int} {M : Mem} (hc : NotAsm c) (hlv : AsgVar ⟨L, a⟩ M lhs bx n sg al) {kl : RExpr}
    {fp : Footprint} (hpe : PE ⟨L, a⟩ M lhs kl) (hfp : Reads fp) (hIK : IKeep I K) (hk : ¬ K bx)
    (hI : I (.expr (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp]) c kk a stk M, log)) :
    Reach (openLTS L E) I W (fun c' => ∃ fp, c' = (.expr (.val (.int z) fp) c kk a stk (storeMem M bx n z), log))
      (.expr (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp]) c kk a stk M, log) := by
  have hrv : ∀ fp, Reads fp → RhsV z (.val (.int z) fp) := fun fp hf =>
    ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => (M' = M ∧ AsgPost ⟨L, a⟩ M lhs f es fty gen tyg catg lg ty bx n z k) ∨
      (M' = storeMem M bx n z ∧ ∃ fp, k = .val (.int z) fp)) μa hc ?_ ?_ ?_ ?_ ?_ ?_ M _
    (.inl ⟨rfl, .node hpe hfp⟩)
  · rintro M' k (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hIK.same rfl rfl hI
    · exact hIK _ _ log M _ rfl rfl (Kept.storeMem hk _ _) hI
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h <;> simp [RExpr.done] at hd
    · exact .done ⟨_, rfl⟩
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h with
      | @node kl fp' hpe' hfp' =>
        have hrd : Redexes L a M' (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp']) :=
          .op (.inl (hlv.inert_node hpe' (hrv fp' hfp'))) (fun k hk' => by
            simp at hk'; rcases hk' with rfl | rfl
            · exact .pe hpe'
            · exact .val)
        refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => asgVal_noCall hpe' hp), hrd.plug, hrd.plugRet,
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe'.reads hfp'), ?_⟩
        intro fn args fty' gen' ty' kids y e' hp
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe'; cases he₀
        · cases (plug_val hp₁).1
      | @pend fp' =>
        have hpi : Inert L a M' (.pend (asgPend bx n z) (.val (.int z) fp')) := hlv.asg.inert_pend
        refine ⟨preOK_none (fun _ _ _ _ _ _ _ _ hp => by cases hp with | pend hp' => cases (plug_val hp').1),
          fun r₀ y r' hp => ?_, fun r₀ y r' hp => ?_, not_exprConflict_pend, ?_⟩
        · cases hp with
          | here => exact .inl hpi
          | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
        · cases hp with
          | here => exact .inl hpi
          | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
        · intro fn args fty' gen' ty' kids y e' hp
          cases hp with
          | pend hp' => cases (plug_val hp').1
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd
    · cases h with
      | @node kl fp' hpe' hfp' =>
        have hnc : ¬ ExprConflict (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp']) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe'.reads hfp')
        cases hdl : kl.done with
        | none =>
          obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe' hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          obtain ⟨r', m'', hred⟩ := hlv.red_exists (ty := ty) hpe' (hrv fp' hfp') (by simp [hdl]) (by simp [RExpr.done])
            hlv.cell
          exact step_of_red hnc rfl .here hred
      | pend =>
        obtain ⟨blk, hb, hokc⟩ := hlv.cell
        exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hokc.2.1)
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd r₀ y r' m' hp hin hred
    · cases h with
      | @node kl fp' hpe' hfp' =>
        rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · rcases hlv.red_node hpe' (hrv fp' hfp') hred with ⟨fp'', rfl, rfl⟩ | ⟨fp'', rfl, rfl⟩
          · exact ⟨.inr ⟨rfl, _, rfl⟩, by simp [μa, μ, μl]⟩
          · exact ⟨.inl ⟨rfl, .pend⟩, by simp [μa, μl]⟩
        · obtain ⟨rfl, hpe'', hlt⟩ := pe_plug_red hpe' hp' hred
          exact ⟨.inl ⟨rfl, .node hpe'' hfp'⟩, by simp only [μa, μl]; omega⟩
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | pend =>
        cases hp with
        | here =>
          obtain ⟨rfl, rfl⟩ := hlv.asg.red_pend hlv.cell rfl hred
          exact ⟨.inr ⟨rfl, _, rfl⟩, by simp [μa, μ]⟩
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · simp [RExpr.done] at hd
  · rintro M' k (⟨rfl, h⟩ | ⟨rfl, fp', rfl⟩) hd l' s hcs'
    · exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases h with
      | @node kl fp' hpe' hfp' =>
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe'; cases he₀
        · cases (plug_val hp₁).1
      | pend =>
        cases hp with
        | pend hp' => cases (plug_val hp').1
    · simp [RExpr.done] at hd

/-- The caller's expression back from the callee: the node with the value
returned. -/
theorem plugRet_asgHole {kl : RExpr} {fp fp' : Footprint} {w : Val} {e : RExpr} (hpe : PE ⟨L, a⟩ m₀ lhs kl)
    (hpr : PlugRet (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .hole fp]) (.hole fp')
      (.val w fp'.settleCall) e) :
    e = .op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val w fp.settleCall] := by
  rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, -⟩ | ⟨k₂, hpr₂, rfl⟩
  · cases he
  · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₁ hpe; cases he₀
  · obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
    cases he; rfl

/-! ### The rules -/

/-- The variable assigned, a name. -/
theorem asgVar_pe_mem {M : Mem} {kl : RExpr} (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hpe : PE ⟨L, a⟩ m₀ lhs kl) :
    PE ⟨L, a⟩ M lhs kl := by
  obtain ⟨r, t, l, rfl, -⟩ := hlv.var
  exact hpe.var_mem

/-- **`x = f(…)`, `f` with a silent specification returning integers**
(module documentation): every execution stores the value `z` returned in
`x`'s cell of the memory `M` of the return, `Post vs m₀ (.int z) M`. -/
theorem exec_asgCallG {Q : State → Prop} {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    (hc : NotAsm c) (hS : SilentSpec L E u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hpre : Pre vs m₀) (hint : ∀ w M, Post vs m₀ w M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hlvR : ∀ w M, Post vs m₀ w M → AsgVar ⟨L, a⟩ M lhs bx n sg al)
    (h : ∀ (z : Int) M fp, Post vs m₀ (.int z) M → MemOK M →
      Exec L E log Q (.expr (.val (.int z) fp) c kk a stk (storeMem M bx n z))) :
    Exec L E log Q (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀) := by
  refine (exec_asgEnter (ty := ty) (cat := cat) (loc := loc) (tyg := tyg) (catg := catg) (lg := lg) (gen := gen) hc hk
    hlv hfs hv).bind ?_
  rintro _ ⟨kl, fp, hpe, hfp, rfl⟩
  refine hS log Q m₀ _ vs hk.ok hpre fun k' m₂ a' w hfn hu hok₂ hpo => ?_
  obtain ⟨z, rfl⟩ := hint _ _ hpo
  refine hk.callee.ret (.int z) hfn hu ⟨fp, _, .kid (i := 1) rfl .here⟩ fun fp' e' hpr => ?_
  rw [plugRet_asgHole hpe hpr]
  refine (exec_asgFinish hc (hlvR _ _ hpo) (asgVar_pe_mem hlv hpe) (reads_settleCall hfp)).bind ?_
  rintro _ ⟨fp'', rfl⟩
  exact h z _ fp'' hpo hok₂

/-- **`x = f(…)`, `f` with an open specification returning integers**:
as `exec_asgCallG`, in the open semantics, under the callee's invariant
`I` (as `reach_callG`), `x`'s cell `bx` not protected. -/
theorem reach_asgCallG {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hc : NotAsm c) (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bx)
    (hI : I (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log))
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al)
    (hlvR : ∀ w log' M, Post log vs m₀ w log' M → AsgVar ⟨L, a⟩ M lhs bx n sg al)
    (h : ∀ (z : Int) log' M fp, Post log vs m₀ (.int z) log' M → MemOK M →
      I (.expr (.val (.int z) fp) c kk a stk (storeMem M bx n z), log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int z) fp) c kk a stk (storeMem M bx n z), log')) :
    Reach (openLTS L E) I W Q (.expr (.src (asgGE lhs f es fty gen tyg catg lg ty cat loc)) c kk a stk m₀, log) := by
  refine (reach_asgEnter (log := log) (ty := ty) (cat := cat) (loc := loc) (tyg := tyg) (catg := catg)
    (lg := lg) (gen := gen) hc hk hlv hfs hv hIK hI).bind ?_
  rintro _ ⟨kl, fp, hpe, hfp, rfl⟩
  refine hS log Q m₀ _ vs hstk (hIK _ _ log m₀ _ rfl rfl (Kept.pushArgs hk.fit hk.ok.fresh hK) hI) hk.ok hpre
    fun k' m₂ a' w log' hI' hfn hu hok₂ hpo => ?_
  obtain ⟨z, rfl⟩ := hint _ _ _ hpo
  refine reach_retInternal (by rw [hfn, hu]; exact hk.callee.retMem) ((ScalarVal.int z).passable _)
    (by rw [hfn]; exact hk.callee.noreturn) ⟨fp, _, .kid (i := 1) rfl .here⟩ hI' fun fp' e' hpr => ?_
  rw [plugRet_asgHole hpe hpr]
  refine (reach_asgFinish hc (hlvR _ _ _ hpo) (asgVar_pe_mem hlv hpe) (reads_settleCall hfp) hIK hkx
    (hIK _ _ log' m₂ _ rfl rfl (Kept.freeAll m₂ _) hI')).bind ?_
  rintro _ ⟨fp'', rfl⟩
  exact h z log' _ fp'' hpo hok₂
    (hIK _ _ log' m₂ _ rfl rfl ((Kept.freeAll m₂ _).trans (Kept.storeMem hkx _ _)) hI'
      ((HeapSame.freeAll _ _).trans (HeapSame.storeMem _ _ _ _)).ok)

/-- **`x = f(…);`**, `f` with a silent specification. -/
theorem exec_asgCallGStmt {Q : State → Prop} {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    (hS : SilentSpec L E u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hpre : Pre vs m₀) (hint : ∀ w M, Post vs m₀ w M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hlvR : ∀ w M, Post vs m₀ w M → AsgVar ⟨L, a⟩ M lhs bx n sg al)
    (h : ∀ (z : Int) M, Post vs m₀ (.int z) M → MemOK M → Exec L E log Q (.stmt .null kk a stk (storeMem M bx n z))) :
    Exec L E log Q (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) kk a stk m₀) :=
  only_exprS.exec <| exec_asgCallG notAsm_discard hS hk hpre hint hfs hv hlv hlvR fun z M _ hpo hok =>
    only_discardV.exec (h z M hpo hok)

/-- **`x = f(…);`**, `f` with an open specification, under its
invariant `I`. -/
theorem reach_asgCallGStmt {I W Q : State × List Event → Prop} {K : BlockId → Prop}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bx)
    (hI : I (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) kk a stk m₀, log))
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al)
    (hlvR : ∀ w log' M, Post log vs m₀ w log' M → AsgVar ⟨L, a⟩ M lhs bx n sg al)
    (h : ∀ (z : Int) log' M, Post log vs m₀ (.int z) log' M → MemOK M →
      I (.stmt .null kk a stk (storeMem M bx n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null kk a stk (storeMem M bx n z), log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asgGE lhs f es fty gen tyg catg lg ty cat loc)) kk a stk m₀, log) :=
  Only.reachK only_exprS hI <| reach_asgCallG notAsm_discard hS hstk hk hIK hK hkx (hIK.same rfl rfl hI) hpre hint hfs hv
    hlv hlvR fun z log' M _ hpo hok hI' =>
      Only.reachK only_discardV hI' (h z log' M hpo hok (hIK.same rfl rfl hI'))
end

end VerifiedCC.Logic.VCG
