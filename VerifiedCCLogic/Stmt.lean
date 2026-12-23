/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.ExprStep

/-!
# Statements

The rules of `c_exec` for statements: each takes `Exec` of the state a
statement's step leads to back to the state before it (the step is the
state's only one, and silent).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- The step of a state is `s'`, its only one. -/
def Only (L : Linked) (E : EnvSpec) (log : List Event) (s s' : State) : Prop :=
  Step L E log s none s' ∧ ∀ l s'', Step L E log s l s'' → l = none ∧ s'' = s'

theorem Only.exec {s s' : State} (h : Only L E log s s') (he : Exec L E log Q s') : Exec L E log Q s :=
  Exec.det h.1 h.2 he

theorem only_nullSeq {s : Stmt} {rest k a stk m} :
    Only L E log (.stmt .null (.seq (s :: rest) k) a stk m) (.stmt s (.seq rest k) a stk m) :=
  ⟨.nullSeq, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_nullSeqEnd {k a stk m} : Only L E log (.stmt .null (.seq [] k) a stk m) (.stmt .null k a stk m) :=
  ⟨.nullSeqEnd, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_nullEnd {bs k a stk m} :
    Only L E log (.stmt .null (.endBlock bs k) a stk m) (.stmt .null k a stk (m.freeAll bs)) :=
  ⟨.nullEnd, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_nullWhile {c body k a stk m} :
    Only L E log (.stmt .null (.loopWhile c body k) a stk m) (.stmt (.while c body) k a stk m) :=
  ⟨.nullWhile, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_exprS {e k a stk m} : Only L E log (.stmt (.expr e) k a stk m) (.expr (.src e) .discard k a stk m) :=
  ⟨.exprS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_whileS {c body k a stk m} :
    Only L E log (.stmt (.while c body) k a stk m) (.expr (.src c) (.whileCond c body) k a stk m) :=
  ⟨.whileS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_retSome {e k a stk m} : Only L E log (.stmt (.ret (some e)) k a stk m) (.expr (.src e) .ret k a stk m) :=
  ⟨.retSome, by intro l s'' hs; cases hs <;> simp_all⟩

/-! ### Value states -/

theorem plug_val {v : Val} {fp : Footprint} {r₀ x r' : RExpr} (h : Plug (.val v fp) r₀ x r') :
    r₀ = .val v fp ∧ r' = x := by cases h; exact ⟨rfl, rfl⟩

theorem plugRet_val {v : Val} {fp : Footprint} {r₀ x r' : RExpr} (h : PlugRet (.val v fp) r₀ x r') :
    r₀ = .val v fp ∧ r' = x := by cases h; exact ⟨rfl, rfl⟩

theorem plugRed_val {v : Val} {fp : Footprint} {r₀ x r' : RExpr} (h : PlugRed (.val v fp) r₀ x r') :
    r₀ = .val v fp ∧ r' = x := by
  unfold PlugRed at h; split at h
  · exact plugRet_val h
  · exact plug_val h

theorem not_redUB_val {X : Ctx} {v : Val} {fp : Footprint} {m : Mem} : ¬ RedUB X (.val v fp) m := by
  intro h
  cases h <;> simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed]
  all_goals first | (cases ‹BFRedex _ _ _›) | skip

theorem not_exprConflict_val {v : Val} {fp : Footprint} : ¬ ExprConflict (.val v fp) := by
  rintro ⟨n, ty, kids, r', e', hp, -⟩; cases (plug_val hp).1

theorem plug_src {e : Ast.Expr} {r₀ x r' : RExpr} (h : Plug (.src e) r₀ x r') : r₀ = .src e ∧ r' = x := by
  cases h; exact ⟨rfl, rfl⟩

theorem plugRet_src {e : Ast.Expr} {r₀ x r' : RExpr} (h : PlugRet (.src e) r₀ x r') : r₀ = .src e ∧ r' = x := by
  cases h; exact ⟨rfl, rfl⟩

theorem not_redUB_src {X : Ctx} {e : Ast.Expr} {m : Mem} : ¬ RedUB X (.src e) m := by
  intro h
  cases h <;> simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed]
  all_goals first | (cases ‹BFRedex _ _ _›) | skip

theorem not_exprConflict_src {e : Ast.Expr} : ¬ ExprConflict (.src e) := by
  rintro ⟨n, ty, kids, r', e', hp, -⟩; cases (plug_src hp).1

theorem inert_val {L : Linked} {a : Act} {m : Mem} {v : Val} {fp : Footprint} : Inert L a m (.val v fp) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intros; simp_all
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := not_redUB_val
  slice := by simp [RedInSlice]

/-- A source expression that is not a statement expression. -/
theorem inert_src {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr}
    (he : ∀ xs body v ty cat loc, e ≠ .mk (.stmtExpr xs body v) ty cat loc) : Inert L a m (.src e) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intros; simp_all
  notStmtExpr := by intro xs body v ty cat loc h; cases h; exact he xs body v ty cat loc rfl
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := not_redUB_src
  slice := by simp [RedInSlice]

theorem not_callStep_val {v : Val} {fp : Footprint} {c k a stk m l s}
    (hs : CallStep L E log (.val v fp) c k a stk m l s) : False := by
  cases hs <;> cases (plug_val ‹Plug _ _ _ _›).1

/-- Closes the goals of the generic expression rules at a value. -/
macro "val_generic" : tactic => `(tactic| first
  | (exact absurd (plug_val ‹Plug (.val _ _) _ _ _›).1 (by simp))
  | (exact absurd (plugRet_val ‹PlugRet (.val _ _) _ _ _›).1 (by simp))
  | (obtain ⟨h₁, -⟩ := plugRed_val ‹PlugRed (.val _ _) _ _ _›; subst h₁; cases ‹Red _ (.val _ _) _ _ _›)
  | (obtain ⟨h₁, -⟩ := plug_val ‹Plug (.val _ _) _ _ _›; subst h₁
     first
      | exact not_redUB_val ‹RedUB _ _ _›
      | (simp [RedInSlice, VolRedex, AtomicRedex, VolRMWRedex] at *; done)
      | (cases ‹AtomicUBSome _ _ _›; done)
      | (cases ‹VolStep _ _ _ _ _ _ _›; done))
  | (obtain ⟨h₁, -⟩ := plugRet_val ‹PlugRet (.val _ _) _ _ _›; subst h₁
     first | (cases ‹AtomicStep _ _ _ _ _ _›; done) | (cases ‹AtomicVolStep _ _ _ _ _ _ _›; done))
  | (obtain ⟨h₁, -⟩ := plug_val ‹Plug2 (.val _ _) _ _ _ _ _›.plug; subst h₁; cases ‹VolRMW _ _ _ _ _ _ _ _›)
  | exact not_exprConflict_val ‹ExprConflict _›
  | exact not_callStep_val ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
  | (simp_all [truth]; done))

theorem only_discardV {v : Val} {fp k a stk m} :
    Only L E log (.expr (.val v fp) .discard k a stk m) (.stmt .null k a stk m) := by
  refine ⟨.discardV, ?_⟩
  intro l s hs
  cases hs
  all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)

theorem only_retV {x : Int} {fp k a stk m} :
    Only L E log (.expr (.val (.int x) fp) .ret k a stk m) (.ret (.int x) k a stk m) := by
  refine ⟨.retV (by simp), ?_⟩
  intro l s hs
  cases hs
  all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)

theorem only_whileV {x : Int} {fp c body k a stk m} :
    Only L E log (.expr (.val (.int x) fp) (.whileCond c body) k a stk m)
      (if x ≠ 0 then .stmt body (.loopWhile c body k) a stk m else .stmt .null k a stk m) := by
  refine ⟨?_, ?_⟩
  · have := Step.whileV (L := L) (E := E) (log := log) (fp := fp) (c := c) (body := body) (k := k) (a := a)
      (stk := stk) (m := m) (v := .int x) (b := x != 0) rfl
    by_cases hx : x = 0 <;> simp_all
  · intro l s hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    rename_i b hb
    simp [truth] at hb; subst hb
    by_cases hx : x = 0 <;> simp_all

theorem only_iteV {x : Int} {fp t e k a stk m} :
    Only L E log (.expr (.val (.int x) fp) (.ite t e) k a stk m) (.stmt (if x ≠ 0 then t else e) k a stk m) := by
  refine ⟨?_, ?_⟩
  · have := Step.iteV (L := L) (E := E) (log := log) (fp := fp) (t := t) (e := e) (k := k) (a := a)
      (stk := stk) (m := m) (v := .int x) (b := x != 0) rfl
    by_cases hx : x = 0 <;> simp_all
  · intro l s hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    rename_i b hb
    simp [truth] at hb; subst hb
    by_cases hx : x = 0 <;> simp_all

end VerifiedCC.Logic
