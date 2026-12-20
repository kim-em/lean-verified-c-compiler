/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.CallEff

/-!
# `x = g(e₁, …, eₙ)`, the callee changing the caller's memory

`exec_asgCallV` with `CalleeSpecR` for `CalleeSpec`: the callee may
change objects of the caller's (such as an array whose address is an
argument, C17 6.5.2.2p4, 6.7.6.3p7), the memory it returns in being one
that `R` relates to the memory of the call. The caller names an
invariant `P` of the memories of the assignment, from the memory before
it (`hP₀`) through the call's return (`hPR`), in which the callee's
precondition `I` holds, the arguments have their values `vs` and the
variable assigned is the cell `b` (`AsgVar`): every execution makes the
call, then stores the value `v` in the cell of the memory `M` it
returns in (`storeMem M b n v`, C17 6.5.16p3), `P M` holding
(`exec_asgCallVR`, `exec_asgCallVRStmt` as a statement).

When the callee's return establishes more than `P` (such as the
contents of an array it filled), the caller names a stronger invariant
`P'` of the memories from the call's return on (`exec_asgCallVRP`,
`exec_asgCallVRPStmt` as a statement): the steps after the return are
the assignment's own, whose node has its right operand done
(`asgPost`, `red_assign_rdone`), and the value is stored in a memory
with `P'`.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The forms of an assignment `x = g(…)` after the call of `g` has
returned: the node with its right operand done, the pending store, the
value. -/
def asgPost : RExpr → Prop
  | .op _ _ [_, kr] => kr.done.isSome = true
  | .pend _ _ => True
  | .val _ _ => True
  | _ => False

/-- **A step of an assignment's node has its right operand done**, when
neither operand is a pending store: each rule for the node (the store, its
deferral, the lift of an operand's pending store) takes its right operand
evaluated. -/
theorem red_assign_rdone {X : Ctx} {l r : Ast.Expr} {ty : QualType} {kl kr r' : RExpr} {m m' : Mem}
    (hl : ∀ st e, kl ≠ .pend st e) (hr : ∀ st e, kr ≠ .pend st e)
    (hred : Red X (.op (.assign l r) ty [kl, kr]) m r' m') : kr.done.isSome := by
  generalize he : RExpr.op (.assign l r) ty [kl, kr] = e at hred
  induction hred generalizing kl kr with
  | defer _ _ _ _ _ _ _ _ ih => exact ih hl hr he
  | @pendLift n ty kids i st k m _ hk =>
    cases he
    match i, hk with
    | 0, hk => cases hk; exact absurd rfl (hl _ _)
    | 1, hk => cases hk; exact absurd rfl (hr _ _)
  | _ => first | (cases he; done) | (cases he; simp_all [RExpr.done, compoundLhs])

/-- **`x = g(e₁, …, eₙ)` stores its value, the callee changing the
caller's memory, with an invariant after the call** (module
documentation): as `exec_asgCallVR`, the memories from the call's return
on also having `P'` (`hPR`), which implies `P` (`hP'`), and the
memory the value is stored in having `P'`. The right operand is the bare
call, with no separate assignment conversion in the AST, as for
`exec_asgCallV`. -/
theorem exec_asgCallVRP {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop} {R : Mem → Mem → Prop} {P P' : Mem → Prop}
    {lhs : Ast.Expr} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int} {vs : List Val}
    {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int v)) (hP₀ : P m₀)
    (hPR : ∀ M M₂, P M → MemOK M → R M M₂ → MemOK M₂ → P' M₂) (hP' : ∀ M, P' M → P M) (hI : ∀ M, P M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hlv : ∀ M, P M → AsgVar ⟨L, a⟩ M lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hpv : ∀ M, P M → argVals ⟨L, a⟩ M es.toList = some vs) :
    Exec L E log (fun s => ∃ M fp, P' M ∧ MemOK M ∧ s = .expr (.val (.int v) fp) c kk a stk (storeMem M b n v))
      (.expr (.src (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) c kk a stk m₀) := by
  have hgood : ∀ {M}, P M → Good ⟨L, a⟩ M lhs := fun {M} _ => by
    obtain ⟨r, t, l, he, hb, -⟩ := (hlv m₀ hP₀).var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => ∃ M, (P M ∧ MemOK M ∧ (asgPost k → P' M)) ∧
      AsgV ⟨L, a⟩ lhs rg tg lvg pTg lfg es ftyg geng tyg catg lg bg ty cat loc b n v M k M')
    μa hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨m₀, ⟨hP₀, hok₀, fun h => by simp [asgPost] at h⟩, .src⟩
  · rintro M' k ⟨M, ⟨hk, hok, hpo⟩, h⟩ hd
    cases h with
    | done => exact .done ⟨M, _, hpo trivial, hok, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok, hpo⟩, h⟩ hd
    cases h with
    | src =>
      have hrd : Redexes L a M' (.src (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat
          loc)) := .src (by intros; simp)
      refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_src, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hrd : Redexes L a M' (.op (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty [kl, kr]) :=
        .op (.inl ((hlv _ hk).inert_node hpe hop.rhsV)) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hop.redexes)
      refine ⟨hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads), ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, kas, hav, rfl⟩ := hop.call_pos (hpv _ hk) hp₁ hkd'
        obtain ⟨s, hs'⟩ := hs.step hok (hI M' hk hok)
          (.kid (i := 1) (n := .assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg))
            (ty := ty) (kids := [kl, _]) rfl (Plug.here (r' := .hole []))) hav
        exact ⟨none, s, hs'⟩
    | @pend fp =>
      have hpi : Inert L a M' (.pend (asgPend b n v) (.val (.int v) fp)) := (hlv _ hk).asg.inert_pend
      refine ⟨fun r₀ y r' hp => ?_, fun r₀ y r' hp => ?_, not_exprConflict_pend, ?_⟩
      · cases hp with
        | here => exact .inl hpi
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
      · cases hp with
        | here => exact .inl hpi
        | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
      · intro fn args fty' gen' ty' kids y e' hp
        cases hp with
        | pend hp' => cases (plug_val hp').1
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok, hpo⟩, h⟩ hd
    cases h with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hpe hop =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        cases hdr : kr.done with
        | none =>
          rcases hop.progress (hpv _ hk) hdr with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨kas, hav, rfl⟩
          · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
          · obtain ⟨s, hs'⟩ := hs.step hok (hI M' hk hok)
              (.kid (i := 1) (n := .assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg))
                (ty := ty) (kids := [kl, _]) rfl (Plug.here (r' := .hole []))) hav
            have hro := hop.rmwOpen
            simp only [RExpr.rmwOpen, heldRead, rmwOpenList, Bool.false_or] at hro
            exact ⟨s, .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hro])⟩
        | some _ =>
          obtain ⟨r', m'', hred⟩ := (hlv _ hk).red_exists (ty := ty) hpe hop.rhsV (by simp [hdl]) (by simp [hdr])
            (hlv _ hk).cell
          exact step_of_red hnc rfl .here hred
    | pend =>
      obtain ⟨blk, hb, hokc⟩ := (hlv _ hk).cell
      exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hokc.2.1)
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok, hpo⟩, h⟩ hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨⟨_, ⟨hk, hok, fun h => by simp [asgPost, RExpr.done] at h⟩, .node (.src (hgood hk)) (.call .src)⟩,
          by simp [μa, μ, μl, esz]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hop =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · have hpost := hpo (red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) hop.rhsV.1 hred)
        rcases (hlv _ hk).red_node hpe hop.rhsV hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨⟨_, ⟨hk, hok, fun _ => hpost⟩, .done⟩, by simp [μa, μ, μl]⟩
        · exact ⟨⟨_, ⟨hk, hok, fun _ => hpost⟩, .pend⟩, by simp [μa, μl]⟩
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨⟨_, ⟨hk, hok, hpo⟩, .node hpe' hop⟩, by simp only [μa, μl]; omega⟩
      · cases hop with
        | val => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
        | call hc =>
          obtain ⟨rfl, hc', hlt⟩ := hc.step hbg (hpv _ hk) hp' hin hred
          exact ⟨⟨_, ⟨hk, hok, fun h => by simp [asgPost, hc'.done] at h⟩, .node hpe (.call hc')⟩,
            by simp only [μa, μl] at hlt ⊢; omega⟩
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := (hlv _ hk).asg.red_pend (hlv _ hk).cell rfl hred
        exact ⟨⟨_, ⟨hk, hok, fun _ => hpo trivial⟩, .done⟩, by simp [μa, μ]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok, hpo⟩, h⟩ hd l' s hcs'
    cases h with
    | src =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases (plug_src hp).1
    | pend =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases hp with
      | pend hp' => cases (plug_val hp').1
    | done => simp [RExpr.done] at hd
    | @node kl kr hpe hop =>
      refine hs.exec hok (hI M' hk hok) (fun fn args fty' gen' ty' kids y e' hp hkd' => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        · obtain ⟨-, kas, hav, rfl⟩ := hop.call_pos (hpv _ hk) hp₁ hkd'
          rcases readyN_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
          · exact ⟨_, _, _, kas, hav, he⟩
          · cases he
      · rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        obtain ⟨rfl, kas', hav', rfl⟩ := hop.call_pos (hpv _ hk) hp₁ (argKids_done hav)
        refine ⟨⟨f, _, .kid (i := 1) rfl .here⟩, fun M₂ fp e'' hk₂ hok₂ hpr => ?_⟩
        rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, -⟩ | ⟨k₂, hpr₂, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₁ hpe; cases he₀
        obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
        cases he
        obtain ⟨r₁, t₁, l₁, rfl, -⟩ := (hlv _ hk).var
        have hP₂ := hPR _ _ hk hok hk₂ hok₂
        refine .done (.inr ⟨M₂, _, rfl, ⟨M₂, ⟨hP' _ hP₂, hok₂, fun _ => hP₂⟩,
          .node hpe.var_mem (.val (reads_settleCall hfr))⟩, ?_⟩)
        simp [μa, μ, μl]


/-- **`x = g(e₁, …, eₙ)` stores its value, the callee changing the
caller's memory** (module documentation). The right operand is the bare
call, with no separate assignment conversion in the AST, as for
`exec_asgCallV`. -/
theorem exec_asgCallVR {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop} {R : Mem → Mem → Prop} {P : Mem → Prop}
    {lhs : Ast.Expr} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int} {vs : List Val}
    {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int v)) (hP₀ : P m₀)
    (hPR : ∀ M M₂, P M → MemOK M → R M M₂ → MemOK M₂ → P M₂) (hI : ∀ M, P M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hlv : ∀ M, P M → AsgVar ⟨L, a⟩ M lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hpv : ∀ M, P M → argVals ⟨L, a⟩ M es.toList = some vs) :
    Exec L E log (fun s => ∃ M fp, P M ∧ MemOK M ∧ s = .expr (.val (.int v) fp) c kk a stk (storeMem M b n v))
      (.expr (.src (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) c kk a stk m₀) :=
  exec_asgCallVRP hc hs hP₀ hPR (fun _ h => h) hI hok₀ hlv hbg hpv

/-- **`x = g(e₁, …, eₙ);`**, the statement: `exec_asgCallVR`, its value
discarded. -/
theorem exec_asgCallVRStmt {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {a : Act}
    {I : Mem → Prop} {R : Mem → Mem → Prop} {P : Mem → Prop} {lhs : Ast.Expr} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
    {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
    {bg : BlockId} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int}
    {vs : List Val} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int v)) (hP₀ : P m₀)
    (hPR : ∀ M M₂, P M → MemOK M → R M M₂ → MemOK M₂ → P M₂) (hI : ∀ M, P M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hlv : ∀ M, P M → AsgVar ⟨L, a⟩ M lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hpv : ∀ M, P M → argVals ⟨L, a⟩ M es.toList = some vs)
    (h : ∀ M, P M → MemOK M → Exec L E log Q (.stmt .null kk a stk (storeMem M b n v))) :
    Exec L E log Q
      (.stmt (.expr (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) kk a stk m₀) :=
  only_exprS.exec <| (exec_asgCallVR notAsm_discard hs hP₀ hPR hI hok₀ hlv hbg hpv).bind fun _ ⟨M, _, hk, hok, he⟩ =>
    he ▸ only_discardV.exec (h M hk hok)

/-- **`x = g(e₁, …, eₙ);`**, the statement, with an invariant after the
call: `exec_asgCallVRP`, its value discarded. -/
theorem exec_asgCallVRPStmt {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {a : Act}
    {I : Mem → Prop} {R : Mem → Mem → Prop} {P P' : Mem → Prop} {lhs : Ast.Expr} {rg : VarRef} {tg : QualType}
    {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
    {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
    {bg : BlockId} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int}
    {vs : List Val} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int v)) (hP₀ : P m₀)
    (hPR : ∀ M M₂, P M → MemOK M → R M M₂ → MemOK M₂ → P' M₂) (hP' : ∀ M, P' M → P M)
    (hI : ∀ M, P M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hlv : ∀ M, P M → AsgVar ⟨L, a⟩ M lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hpv : ∀ M, P M → argVals ⟨L, a⟩ M es.toList = some vs)
    (h : ∀ M, P' M → MemOK M → Exec L E log Q (.stmt .null kk a stk (storeMem M b n v))) :
    Exec L E log Q
      (.stmt (.expr (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) kk a stk m₀) :=
  only_exprS.exec <| (exec_asgCallVRP notAsm_discard hs hP₀ hPR hP' hI hok₀ hlv hbg hpv).bind
    fun _ ⟨M, _, hk, hok, he⟩ => he ▸ only_discardV.exec (h M hk hok)

end VerifiedCC.Logic
