/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallCond

/-!
# Assignment of a conditional of pure operands to an integer variable

`x = c ? t : e;`, for an integer variable `x` whose object is a cell
(`AsgVar`) and pure integer operands `c`, `t` and `e` (`CondOK`: the
condition's truth `bc`, the picked branch's value `z`). C17 6.5.15p4
evaluates the condition, then, after a sequence point, the branch it
picks; the value computation of the right operand is sequenced before
the store (6.5.16p3). The assignment as it is evaluated (`AsgK`) is the
source, the node with the left operand partly evaluated (`PE`) and the
right a partly evaluated conditional (`CondF`), the pending store of `z`,
or `z` stored. Every execution stores `z` in the cell, silently, and
nothing else changes the memory (`exec_asgCond`, `exec_asgCondStmt`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

section
variable (X : Ctx) (m : Mem) (lhs c t e : Ast.Expr) (tyc : QualType) (catc : ValueCat) (locc : SrcPos)
  (ty : QualType) (cat : ValueCat) (loc : SrcPos) (bc : Bool) (b n : Nat) (z : Int)

/-- **The assignment `x = c ? t : e` as it is evaluated** from `m`, in
the memory given last: the source; the node with its operands partly
evaluated; the pending store of `z`; or `z`, stored. -/
inductive AsgK : RExpr → Mem → Prop
  | src : AsgK (.src (.mk (.assign lhs (.mk (.cond c t e) tyc catc locc)) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → CondF X m c t e tyc catc locc bc z kr →
      AsgK (.op (.assign lhs (.mk (.cond c t e) tyc catc locc)) ty [kl, kr]) m
  | pend {fp} : AsgK (.pend (asgPend b n z) (.val (.int z) fp)) m
  | done {fp} : AsgK (.val (.int z) fp) (storeMem m b n z)
end

/-- The conditional's forms are those of a right operand of value `z`. -/
theorem CondF.rhsV {X : Ctx} {m : Mem} {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {bc : Bool} {z : Int} {k : RExpr} (h : CondF X m c t e ty cat loc bc z k) : RhsV z k :=
  ⟨h.not_pend, fun _ hd => h.done hd⟩

/-- **`x = c ? t : e` stores the picked branch's value**: for an integer
variable `x` whose object is the cell `b` (`AsgVar`) and the operands as
`CondOK` says, every execution from the assignment's source, in a
continuation not in an `asm`, reaches its value `z` with `z` stored in
the cell (`storeMem m b n z`), silently. -/
theorem exec_asgCond {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {m : Mem}
    {lhs c t e : Ast.Expr} {tyc : QualType} {catc : ValueCat} {locc : SrcPos} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {bc : Bool} {b n : Nat} {sg : Bool} {al : Nat} {z : Int} {cc : ExprCont} {kk : Cont}
    {stk : List Frame} (hc : NotAsm cc) (hl : AsgVar ⟨L, a⟩ m lhs b n sg al)
    (hok : CondOK ⟨L, a⟩ m c t e tyc bc z) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.int z) fp) cc kk a stk (storeMem m b n z))
      (.expr (.src (.mk (.assign lhs (.mk (.cond c t e) tyc catc locc)) ty cat loc)) cc kk a stk m) := by
  have hgood : Good ⟨L, a⟩ m lhs := by
    obtain ⟨r, t, l, he, hb, -⟩ := hl.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  have hnoCall : ∀ {r : RExpr} {M : Mem}, AsgK ⟨L, a⟩ m lhs c t e tyc catc locc ty cat loc bc b n z r M →
      ∀ fn args fty' gen' ty' kids y e', ¬ Plug r (.op (.call fn args fty' gen') ty' kids) y e' := by
    intro r M h fn args fty' gen' ty' kids y e' hp
    cases h with
    | src => cases (plug_src hp).1
    | node hpe hk =>
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · exact hk.not_plug_call hp₁
    | pend =>
      cases hp with
      | pend hp' => cases (plug_val hp').1
    | done => cases (plug_val hp).1
  refine exec_calls (L := L) (E := E) (log := log) (c := cc) (k := kk) (a := a) (stk := stk)
    (fun M r => AsgK ⟨L, a⟩ m lhs c t e tyc catc locc ty cat loc bc b n z r M) μa hc ?_ ?_ ?_ ?_ ?_ m _ .src
  · rintro M r h hd
    cases h with
    | done => exact .done ⟨_, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M r h hd
    refine ⟨?_, ?_, ?_, fun fn args fty' gen' ty' kids y e' hp => absurd hp (hnoCall h _ _ _ _ _ _ _ _)⟩
    · cases h with
      | src => exact (Redexes.src (L := L) (a := a) (m := m) (by intros; simp)).plug
      | node hpe hk =>
        exact (Redexes.op (.inl (hl.inert_node hpe hk.rhsV)) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hk.redexes hok)).plug
      | @pend fp =>
        intro r₀ y r' hp
        cases hp with
        | here => exact .inl hl.asg.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
      | done => simp [RExpr.done] at hd
    · cases h with
      | src => exact (Redexes.src (L := L) (a := a) (m := m) (by intros; simp)).plugRet
      | node hpe hk =>
        exact (Redexes.op (.inl (hl.inert_node hpe hk.rhsV)) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hk.redexes hok)).plugRet
      | @pend fp =>
        intro r₀ y r' hp
        cases hp with
        | here => exact .inl hl.asg.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
      | done => simp [RExpr.done] at hd
    · cases h with
      | src => exact not_exprConflict_src
      | node hpe hk =>
        exact not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hk.reads)
      | pend => exact not_exprConflict_pend
      | done => simp [RExpr.done] at hd
  · rintro M r h hd
    cases h with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hpe hk =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (.mk (.cond c t e) tyc catc locc)) ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hk.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        cases hdr : kr.done with
        | none =>
          obtain ⟨r₀, y, r', hp, hb, hred⟩ := hk.progress hok hdr
          exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
        | some _ =>
          obtain ⟨r', m'', hred⟩ := hl.red_exists (ty := ty) hpe hk.rhsV (by simp [hdl]) (by simp [hdr]) hl.cell
          exact step_of_red hnc rfl .here hred
    | pend =>
      obtain ⟨blk, hb, hokc⟩ := hl.cell
      exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hokc.2.1)
    | done => simp [RExpr.done] at hd
  · rintro M r h hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨.node (.src hgood) .src, by simp [μa, μ, μl]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hk =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · rcases hl.red_node hpe hk.rhsV hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [μa, μ, μl]⟩
        · exact ⟨.pend, by simp [μa, μl]⟩
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨.node hpe' hk, by simp only [μa, μl]; omega⟩
      · obtain ⟨rfl, hk', hlt⟩ := hk.step hok hp' hred
        exact ⟨.node hpe hk', by simp only [μa, μl]; omega⟩
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := hl.asg.red_pend hl.cell rfl hred
        exact ⟨.done, by simp [μa, μ]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  · rintro M r h hd l' s hcs'
    exfalso
    obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
    exact hnoCall h _ _ _ _ _ _ _ _ hp

/-- **The statement `x = c ? t : e;`**: it stores the picked branch's
value `z` in `x`'s cell, then execution goes on. -/
theorem exec_asgCondStmt {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {a : Act}
    {m : Mem} {lhs c t e : Ast.Expr} {tyc : QualType} {catc : ValueCat} {locc : SrcPos} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {bc : Bool} {b n : Nat} {sg : Bool} {al : Nat} {z : Int} {kk : Cont}
    {stk : List Frame} (hl : AsgVar ⟨L, a⟩ m lhs b n sg al) (hok : CondOK ⟨L, a⟩ m c t e tyc bc z)
    (h : Exec L E log Q (.stmt .null kk a stk (storeMem m b n z))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs (.mk (.cond c t e) tyc catc locc)) ty cat loc)) kk a stk m) :=
  only_exprS.exec <| (exec_asgCond notAsm_discard hl hok).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

end VerifiedCC.Logic
