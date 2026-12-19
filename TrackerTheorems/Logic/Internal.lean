/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.Open

/-!
# Calls into the units, in the open semantics

A ready call `f(e)` (`ready1`) whose calls are all internal steps into
the callee's body, silently (`reach_ready1_internal`); a function that
returns no value, called as a statement, returns to its caller's next
statement (`exec_retVoid`); and the silent end of a body
(`exec_bodyEnd`).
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
    (hc : NotAsm c) (hfa : Reads fpa) (hint : CallsInternal L m (ready1 r t lv pT lf e fty gen ty bf v fpa))
    (hcs : ∃ s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m none s) (hP : P log)
    (hk : ∀ s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m none s →
      Reach (openLTS L E) (fun c => P c.2) W Q (s, log)) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m, log) := by
  obtain ⟨s₀, hs₀⟩ := hcs
  have hst := step_of_ready1 hfa hs₀
  obtain ⟨h1, h2, h3, h4, h5⟩ := silent_node hst log
  refine .step hP h1 h2 h3 h4 h5 ⟨none, (s₀, log), hst, by simp⟩ fun l s hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  have hcs' := step_ready1 hc hfa ⟨_, _, hs₀⟩ hs
  obtain ⟨rfl, -⟩ := callStep_internal hint hcs'
  rcases s with ⟨s, lg⟩
  simp only [Option.toList_none, List.append_nil] at hlog; subst hlog
  exact hk s hcs'
end

/-- **A return of no value into a call statement**: the caller goes on
to its next statement. -/
theorem exec_retVoid {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {a : Act}
    {fp : Footprint} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem} (hnr : ¬ L.NoreturnFn a.fn)
    (h : Exec L E log Q (.stmt .null k' a' stk (m.freeAll k.scopes))) :
    Exec L E log Q (.ret .void k a (.internal (.hole fp) .discard k' a' :: stk) m) :=
  exec_retInternal (by simp [Passable, Val.Indet]) hnr ⟨_, _, .here⟩ fun fp' e' hp => by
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

end VerifiedCC.Logic
