/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.Open

/-!
# Calls into the units, in the open semantics

A ready call `f(e)` (`ready1`) whose calls are all internal steps into
the callee's body, silently (`reach_ready1_internal`); a function that
returns no value, called as a statement, returns to its caller's next
statement (`exec_retVoid`); `return;` (`only_retNone`); the silent end of
a body (`exec_bodyEnd`); and a ready call of several arguments into the
units, a silent segment of `C.Step` (`Exec`, `exec_readyN_internal`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {v : Int} {fpa : Footprint} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **A ready call into the units** steps, silently, to its call steps'
states. -/
theorem reach_ready1_internal [E.PreTrue] {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hc : NotAsm c) (hint : CallsInternal L m (ready1 r t lv pT lf e fty gen ty bf v fpa))
    (hcs : ∃ s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m none s) (hP : P log)
    (hk : ∀ s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m none s →
      Reach (openLTS L E) (fun c => P c.2) W Q (s, log)) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m, log) := by
  obtain ⟨s₀, hs₀⟩ := hcs
  have hst := step_of_ready1 hs₀
  obtain ⟨h1, h2, h3, h4, h5⟩ := silent_node hst log
  refine .step hP h1 h2 h3 h4 h5 ⟨none, (s₀, log), hst, by simp⟩ fun l s hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  have hcs' := step_ready1 hc ⟨_, _, hs₀⟩ hs
  obtain ⟨rfl, -⟩ := callStep_internal hint hcs'
  rcases s with ⟨s, lg⟩
  simp only [Option.toList_none, List.append_nil] at hlog; subst hlog
  exact hk s hcs'
end

/-- **A return of no value into a call statement**: the caller goes on
to its next statement. -/
theorem exec_retVoid {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {a : Act}
    {fp : Footprint} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false)
    (hnr : ¬ L.NoreturnFn a.fn) (h : Exec L E log Q (.stmt .null k' a' stk (m.freeAll k.scopes))) :
    Exec L E log Q (.ret .void k a (.internal (.hole fp) .discard k' a' :: stk) m) :=
  exec_retInternal hrm (by simp [Passable, Val.Indet]) hnr ⟨_, _, .here⟩ fun fp' e' hp => by
    obtain ⟨-, rfl⟩ := plugRet_hole hp
    exact only_discardV.exec h

theorem only_nullStop {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {stk : List Frame} {m : Mem} :
    Only L E log (.stmt .null .stop a stk m) (.ret .void .stop a stk m) :=
  ⟨.nullStop, by intro l s hs; cases hs <;> simp_all⟩

/-- **The end of a body** whose last statement is an expression
statement, its value discarded: its blocks die and it returns no value. -/
theorem exec_bodyEnd {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {w : Val} {fp : Footprint}
    {bs bs' : List BlockId} {a : Act} {stk : List Frame} {m : Mem}
    (h : Exec L E log Q (.ret .void .stop a stk ((m.freeAll bs).freeAll bs'))) :
    Exec L E log Q (.expr (.val w fp) .discard (.seq [] (.endBlock bs (.endBlock bs' .stop))) a stk m) :=
  only_discardV.exec (exec_nullSeqEnd (exec_nullEnd (exec_nullEnd (only_nullStop.exec h))))

theorem ArgVals.valsOf {kas : List RExpr} {vs : List Val} (h : ArgVals kas vs) :
    ∃ fps, C.valsOf kas = some (vs, fps) ∧ ∀ f ∈ fps, Reads f := by
  induction h with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons hr _ ih =>
    obtain ⟨fps, h, hr'⟩ := ih
    exact ⟨_ :: fps, by simp [C.valsOf, h]; rfl, by simpa using ⟨hr, hr'⟩⟩

theorem only_retNone {L : Linked} {E : EnvSpec} {log : List Event} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} :
    Only L E log (.stmt (.ret none) k a stk m) (.ret .void k a stk m) :=
  ⟨.retNone, by intro l s hs; cases hs <;> simp_all⟩

/-- **A ready call into the units, of several arguments**: in a
continuation not in an `asm` (`NotAsm`), given a call step from it
(`hcs`, so no `Step.callUB`), its steps are its call steps, all silent
(`CallsInternal`). -/
theorem exec_readyN_internal {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop}
    {a : Act} {m : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
    {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {bf : BlockId} {kas : List RExpr}
    {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}
    (hc : NotAsm c) (hav : ArgVals kas vs) (hint : CallsInternal L m (readyN r t lv pT lf es fty gen ty bf kas))
    (hcs : ∃ s, CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m none s)
    (hk : ∀ s, CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m none s → Exec L E log Q s) :
    Exec L E log Q (.expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m) := by
  obtain ⟨s₀, hs₀⟩ := hcs
  refine .step ⟨s₀, step_of_readyN hav hs₀⟩ (fun l s hs => ?_) fun s hs => hk s (step_readyN hc hav ⟨_, _, hs₀⟩ hs)
  exact (callStep_internal hint (step_readyN hc hav ⟨_, _, hs₀⟩ hs)).1

end VerifiedCC.Logic
