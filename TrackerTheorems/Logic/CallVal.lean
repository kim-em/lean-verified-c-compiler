/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Frame

/-!
# A call whose value is used whole

(Sketch; the definition is normative.) The direct call `g(e₁, …, eₙ)` of a function defined in one of the
units (`g` the function's designator, not a function pointer object
read first), its arguments pure
(`CallN`), as a whole expression or as the right operand of an
assignment, its value used as it is:

* the call alone (`exec_callV`): every execution makes the call and
  reaches its value `w`, in a sound memory that keeps the caller's;
* `T *x = g(e₁, …, eₙ);`, the declaration of a pointer local initialised
  by a call returning a pointer (`exec_initPtrCall`, C17 6.7.9p11: the
  initial value is the call's, converted as by assignment, here of the
  same type);
* `x = g(e₁, …, eₙ)`, an assignment of its integer value to an integer
  variable (`AsgV`, `exec_asgCallV`, `exec_asgCallVStmt` as a statement).

What they assume of `g` is `CalleeSpec`'s, as `exec_asgCall` does.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w : Val}
  {vs : List Val}

theorem argKids_done {kas : List RExpr} (hav : ArgVals kas vs) :
    ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
  intro kd hkd; simp at hkd; rcases hkd with rfl | hkd
  · simp [RExpr.done]
  · exact hav.done kd hkd

/-- **The call `g(e₁, …, eₙ)` reaches its value**: for `g` meeting
`CalleeSpec` with its arguments' values `vs` and its result `w`, from a
sound memory `m₀` with the callee's precondition `I` (in every sound
memory that keeps `m₀`), every execution makes the call and reaches the value
`w`, in a sound memory `M` that keeps `m₀`. -/
theorem exec_callV {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpec L E log a I bg es ftyg vs w) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ M fp, Keeps m₀ M ∧ MemOK M ∧ s = .expr (.val w fp) c kk a stk M)
      (.expr (.src (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) c kk a stk m₀) := by
  have hRA : ∀ {M}, Keeps m₀ M → ReadsAlike ⟨L, a⟩ M m₀ := fun hk => readsAlike_of_keeps hok₀.fresh hk
  have hpv : ∀ {M}, Keeps m₀ M → argVals ⟨L, a⟩ M es.toList = some vs := fun hk => by
    rw [argVals_alike (hRA hk)]; exact hv
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => (Keeps m₀ M ∧ MemOK M) ∧ CallV ⟨L, a⟩ M rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k)
    μ hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨⟨Keeps.refl hok₀.fresh, hok₀⟩, .call .src⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨rfl, -⟩ := h.done hfp
    exact .done ⟨M, fp, hk', hok, rfl⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    have hrd := h.redexes
    refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨-, kas, hav, rfl⟩ := h.call_pos (hpv hk') hp hkd'
    obtain ⟨s, hs'⟩ := hs.step hok (hI M hk' hok) (Plug.here (r' := .hole [])) hav
    exact ⟨none, s, hs'⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    rcases h.progress (hpv hk') hd with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨kas, hav, rfl⟩
    · exact step_of_red (not_exprConflict_of_reads h.reads) hb hp hred
    · obtain ⟨s, hs'⟩ := hs.step hok (hI M hk' hok) (Plug.here (r' := .hole [])) hav
      exact ⟨s, .call (not_exprConflict_of_reads h.reads) hs' h.rmwOpen⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd r₀ y r' m' hp hin hred
    obtain ⟨rfl, h', hlt⟩ := h.step hbg (hpv hk') hp hin hred
    exact ⟨⟨⟨hk', hok⟩, h'⟩, hlt⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd l' s hcs'
    refine hs.exec hok (hI M hk' hok) (fun fn args fty' gen' ty' kids y e' hp hkd' => ?_)
      (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
    · obtain ⟨-, kas, hav, rfl⟩ := h.call_pos (hpv hk') hp hkd'
      rcases readyN_plug hav hp with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨_, _, _, kas, hav, he⟩
      · cases he
    · obtain ⟨rfl, kas', hav', rfl⟩ := h.call_pos (hpv hk') hp (argKids_done hav)
      refine ⟨⟨f, _, .here⟩, fun M₂ fp e'' hk₂ hok₂ hpr => ?_⟩
      obtain ⟨he, rfl⟩ := plugRet_hole hpr
      cases he
      refine .done (.inr ⟨M₂, _, rfl, ⟨⟨hk'.trans hk₂, hok₂⟩, .val (reads_settleCall hfr)⟩, ?_⟩)
      simp [μ, μl]

/-- **`T *x = g(e₁, …, eₙ);`**: the declaration of a pointer local `x`
(`PtrVar`) whose object is the cell `b` of the caller's memory,
initialised by a call of `g` returning the pointer `q` (C17 6.7.9p11),
as in `exec_callV`: every execution makes the call, which returns in a
sound memory `M` that keeps the caller's, then stores `q` in the cell,
and goes on from `storePtrMem M b 0 q`: `M` is the framed, sound memory
at the return, and the continuation establishes what it needs of
`storePtrMem M b 0 q` (C17 6.7.9p11). The initializer is the bare call
(`callNE`), with no conversion node in the AST: it covers a call whose
type is already `x`'s, not one the frontend wraps in a conversion, such
as `const int *x = g();` for `int *g(void)`. -/
theorem exec_initPtrCall {Q : State → Prop} {x : String} {k : Cont} {stk : List Frame} {m₀ : Mem} {b : BlockId}
    {lv : LocalVar} {q : Ptr}
    (hs : CalleeSpec L E log a I bg es ftyg vs (.ptr q)) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hpv : PtrVar L.target lv)
    (hcb : CellAt m₀ b 8 8) (hbl : b < m₀.next)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ M, Keeps m₀ M → MemOK M → Exec L E log Q (.stmt .null k a stk (storePtrMem M b 0 q))) :
    Exec L E log Q (.stmt (.init x #[.store #[] (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)]) k a stk m₀) := by
  refine exec_initEnter hb hlv hpv.not_comp (hpv.no_bf _ _) ((exec_callV notAsm_init hs hI hok₀ hbg hv).bind ?_)
  rintro _ ⟨M, fp, hk', hok, rfl⟩
  obtain ⟨blk, hblk, hcok⟩ := hcb
  obtain ⟨c, hch, hacc⟩ := hpv.access
  exact exec_initValPtr hch hpv.not_comp (hacc _) hpv.not_vol
    ⟨blk, by rw [hk'.old b hbl]; exact hblk, readOK_of_cellOK hcok⟩ (h M hk' hok)
end

/-! ### `x = g(e₁, …, eₙ)` -/

theorem CallV.rhsV {X : Ctx} {m : Mem} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
    {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
    {bg : BlockId} {w : Int} {k : RExpr} (h : CallV X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.int w) k) :
    RhsV w k :=
  ⟨h.not_pend, fun _ hf => h.done hf⟩

section
variable (X : Ctx) (lhs : Ast.Expr)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId)
  (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (v : Int)

/-- **The assignment `x = g(e₁, …, eₙ)` as it is evaluated**, the first
memory index `M` the current memory before the assignment's store (it
moves on across the call, to the one the call returns: its `next` no
smaller, `Keeps.next_le`, and equal only when no block is allocated in
the whole execution of the call, the calls it makes included; any blocks
it allocated are dead at its return), the last the memory of the
runtime expression: the source; the node with its
operands partly evaluated (`PE`, `CallV`, `g` returning `v`); the
pending store of `v`; or the value `v`, stored. -/
inductive AsgV : Mem → RExpr → Mem → Prop
  | src {M} : AsgV M (.src (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) M
  | node {M kl kr} : PE X M lhs kl → CallV X M rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.int v) kr →
      AsgV M (.op (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty [kl, kr]) M
  | pend {M fp} : AsgV M (.pend (asgPend b n v) (.val (.int v) fp)) M
  | done {M fp} : AsgV M (.val (.int v) fp) (storeMem M b n v)
end

/-- **`x = g(e₁, …, eₙ)` stores its value**: for an integer variable `x`
whose object is the cell `b` (`AsgVar`) and `g` returning the integer
`v` with its arguments as in `exec_callV` (`CalleeSpec`), from a sound
memory `m₀` the caller's variables are in, every execution makes the
call of `g`, which returns in a sound memory `M` that keeps `m₀`, then
stores `v` in the cell of `M` (`storeMem M b n v`, C17 6.5.16p3), the
assignment's value `v`. The right operand
is the bare call, with no separate assignment conversion in the AST: the
C reading (C17 6.5.16.1p2, 6.5.16p3) holds when the frontend needs none,
`v` already of `x`'s type. -/
theorem exec_asgCallV {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {lhs : Ast.Expr} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int} {vs : List Val}
    {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpec L E log a I bg es ftyg vs (.int v)) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hX : ∀ x b, refBlock ⟨L, a⟩ x = some b → b < m₀.next)
    (hl : AsgVar ⟨L, a⟩ m₀ lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ M fp, Keeps m₀ M ∧ MemOK M ∧ s = .expr (.val (.int v) fp) c kk a stk (storeMem M b n v))
      (.expr (.src (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) c kk a stk m₀) := by
  have hbl : b < m₀.next := by obtain ⟨r, t, l, -, hb, -⟩ := hl.var; exact hX r b hb
  have hRA : ∀ {M}, Keeps m₀ M → ReadsAlike ⟨L, a⟩ M m₀ := fun hk => readsAlike_of_keeps hok₀.fresh hk
  have hpv : ∀ {M}, Keeps m₀ M → argVals ⟨L, a⟩ M es.toList = some vs := fun hk => by
    rw [argVals_alike (hRA hk)]; exact hv
  have hlv : ∀ {M}, Keeps m₀ M → AsgVar ⟨L, a⟩ M lhs b n sg al := fun hk => hl.of_blocks (hk.old b hbl)
  have hgood : ∀ {M}, Keeps m₀ M → Good ⟨L, a⟩ M lhs := fun hk => by
    obtain ⟨r, t, l, he, hb, -⟩ := hl.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => ∃ M, (Keeps m₀ M ∧ MemOK M) ∧
      AsgV ⟨L, a⟩ lhs rg tg lvg pTg lfg es ftyg geng tyg catg lg bg ty cat loc b n v M k M')
    μa hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨m₀, ⟨Keeps.refl hok₀.fresh, hok₀⟩, .src⟩
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd
    cases h with
    | done => exact .done ⟨M, _, hk, hok, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd
    cases h with
    | src =>
      have hrd : Redexes L a M' (.src (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat
          loc)) := .src (by intros; simp)
      refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_src, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hrd : Redexes L a M' (.op (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty [kl, kr]) :=
        .op (.inl ((hlv hk).inert_node hpe hop.rhsV)) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hop.redexes)
      refine ⟨hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads), ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨-, kas, hav, rfl⟩ := hop.call_pos (hpv hk) hp₁ hkd'
        obtain ⟨s, hs'⟩ := hs.step hok (hI M' hk hok)
          (.kid (i := 1) (n := .assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg))
            (ty := ty) (kids := [kl, _]) rfl (Plug.here (r' := .hole []))) hav
        exact ⟨none, s, hs'⟩
    | @pend fp =>
      have hpi : Inert L a M' (.pend (asgPend b n v) (.val (.int v) fp)) := (hlv hk).asg.inert_pend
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
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd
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
          rcases hop.progress (hpv hk) hdr with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨kas, hav, rfl⟩
          · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
          · obtain ⟨s, hs'⟩ := hs.step hok (hI M' hk hok)
              (.kid (i := 1) (n := .assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg))
                (ty := ty) (kids := [kl, _]) rfl (Plug.here (r' := .hole []))) hav
            have hro := hop.rmwOpen
            simp only [RExpr.rmwOpen, heldRead, rmwOpenList, Bool.false_or] at hro
            exact ⟨s, .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hro])⟩
        | some _ =>
          obtain ⟨r', m'', hred⟩ := (hlv hk).red_exists (ty := ty) hpe hop.rhsV (by simp [hdl]) (by simp [hdr])
            (hlv hk).cell
          exact step_of_red hnc rfl .here hred
    | pend =>
      obtain ⟨blk, hb, hokc⟩ := (hlv hk).cell
      exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hokc.2.1)
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨⟨_, ⟨hk, hok⟩, .node (.src (hgood hk)) (.call .src)⟩, by simp [μa, μ, μl, esz]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hop =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · rcases (hlv hk).red_node hpe hop.rhsV hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨⟨_, ⟨hk, hok⟩, .done⟩, by simp [μa, μ, μl]⟩
        · exact ⟨⟨_, ⟨hk, hok⟩, .pend⟩, by simp [μa, μl]⟩
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨⟨_, ⟨hk, hok⟩, .node hpe' hop⟩, by simp only [μa, μl]; omega⟩
      · obtain ⟨rfl, hop', hlt⟩ := hop.step hbg (hpv hk) hp' hin hred
        exact ⟨⟨_, ⟨hk, hok⟩, .node hpe hop'⟩, by simp only [μa, μl]; omega⟩
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := (hlv hk).asg.red_pend (hlv hk).cell rfl hred
        exact ⟨⟨_, ⟨hk, hok⟩, .done⟩, by simp [μa, μ]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd l' s hcs'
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
        · obtain ⟨-, kas, hav, rfl⟩ := hop.call_pos (hpv hk) hp₁ hkd'
          rcases readyN_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
          · exact ⟨_, _, _, kas, hav, he⟩
          · cases he
      · rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        obtain ⟨rfl, kas', hav', rfl⟩ := hop.call_pos (hpv hk) hp₁ (argKids_done hav)
        refine ⟨⟨f, _, .kid (i := 1) rfl .here⟩, fun M₂ fp e'' hk₂ hok₂ hpr => ?_⟩
        rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, -⟩ | ⟨k₂, hpr₂, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₁ hpe; cases he₀
        obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
        cases he
        have hra := readsAlike_of_keeps (X := ⟨L, a⟩) hk.fresh hk₂
        refine .done (.inr ⟨M₂, _, rfl, ⟨M₂, ⟨hk.trans hk₂, hok₂⟩,
          .node (hpe.alike hra) (.val (reads_settleCall hfr))⟩, ?_⟩)
        simp [μa, μ, μl]

/-- **`x = g(e₁, …, eₙ);`**, the statement: `exec_asgCallV`, its value
discarded (with its premise of no separate assignment conversion). -/
theorem exec_asgCallVStmt {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {a : Act}
    {I : Mem → Prop} {lhs : Ast.Expr} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
    {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
    {bg : BlockId} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int}
    {vs : List Val} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hs : CalleeSpec L E log a I bg es ftyg vs (.int v)) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hX : ∀ x b, refBlock ⟨L, a⟩ x = some b → b < m₀.next)
    (hl : AsgVar ⟨L, a⟩ m₀ lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ M, Keeps m₀ M → MemOK M → Exec L E log Q (.stmt .null kk a stk (storeMem M b n v))) :
    Exec L E log Q
      (.stmt (.expr (.mk (.assign lhs (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc)) kk a stk m₀) :=
  only_exprS.exec <| (exec_asgCallV notAsm_discard hs hI hok₀ hX hl hbg hv).bind fun _ ⟨M, _, hk, hok, he⟩ =>
    he ▸ only_discardV.exec (h M hk hok)

end VerifiedCC.Logic
