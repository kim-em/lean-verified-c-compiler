/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.OutWait
import TrackerTheorems.Run

/-!
# A pending output call, in the open semantics

From the waiting state of a pending output call (`printf`, `puts`,
`fputs`), every execution idles, breaks the contract, makes partial
responses (`envStep`s), each extending the call's history, and finally
returns, the call's value its result (`reach_outWait`). The partial
responses are finitely many: each lowers a measure of the history
(`hμ`), as rule 8 of docs/design/TRACKER-THEOREMS.md section 4.1 gives
for the stdio contracts (each `envStep` writes at least one byte of the
call's text, `outs_lt`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

/-- **The waits of a pending output call** (module documentation): with
the waiting states `W` and the invariant `P` of the trace, from the
history `hist` and the trace `log`, a derivation to the continuation
`hk` gives, for every return the contract allows after every sequence
of partial responses it allows. -/
theorem reach_outWait {L : Linked} {E : EnvSpec} {P : List Event → Prop} {W Q : State × List Event → Prop}
    {f : String} {args : List AbiVal} {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {R : Nat → Prop} (μ : List Event → Nat)
    (hshape : ∀ std hl args' hist' V₀ V ev, (E.contract f).allowed std hl args' hist' V₀ V ev → IsResp ev)
    (hreads : ∀ log hist ev ops, (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log))
      args (Event.eraseLog hist) m.lastView m.sharedView ev → envRespOps ev = some ops → Libc.OutOps R ops)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true)
    (hcl : m.EnvClosed) (hnf : NoFragsAt m R)
    (hμ : ∀ log hist ops, (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
      (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) → μ (hist ++ [.envStep ops]) < μ hist)
    (hW : ∀ hist log, P log → W (.wait (.pending f args hist rt e c k a :: stk) m, log))
    (hP : ∀ log hist ops, P log → (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log))
      args (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) → P (log ++ [.envStep ops]))
    (hk : ∀ log hist r ops m₂ v fp e', P log →
      (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args
        (Event.eraseLog hist) m.lastView m.sharedView (.extRet r ops) →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v →
      PlugRet e (.hole fp) (.val v fp.settleCall) e' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.expr e' c k a stk m₂.popView, log ++ [.extRet r ops])) :
    ∀ hist log, P log →
      Reach (openLTS L E) (fun c => P c.2) W Q (.wait (.pending f args hist rt e c k a :: stk) m, log) := by
  intro hist
  induction hn : μ hist using Nat.strongRecOn generalizing hist with
  | _ n ih =>
  intro log hl
  refine .wait (hW hist log hl) hl (by simp [openLTS]) fun l s' hs hn' he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases s' with ⟨s', lg'⟩
  simp only at hs hlog; subst hlog
  rcases step_outWait hshape (hreads log hist) hnr hcl hnf hs with
    ⟨rfl, rfl⟩ | ⟨ev, rfl, rfl⟩ | ⟨ops, rfl, hal, rfl⟩ | ⟨r, ops, m₂, v, fp, e', rfl, hal, hof, hp, rfl⟩
  · exact absurd ⟨by simp, rfl⟩ hn'
  · exact absurd (by simp [openLTS]) he
  · simpa using ih _ (hn ▸ hμ _ _ _ hal) _ rfl _ (hP _ _ _ hl hal)
  · simpa using hk _ _ _ _ _ _ _ _ hl hal hof hp

/-! ### The measure: bytes left to write -/

/-- An output call's partial response lowers the count of the bytes of
its text `text` left to write. -/
theorem outs_lt {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {ops : List EnvOp} (h : Libc.OutResp R ok bad text hist (.envStep ops)) :
    text.length - (Libc.histOuts (hist ++ [.envStep ops])).length < text.length - (Libc.histOuts hist).length := by
  obtain ⟨-, hne, hp⟩ := h
  have hl := hp.length_le
  have : (Libc.outs ops).length ≠ 0 := by simpa using hne
  simp only [Libc.histOuts, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append] at hl ⊢
  omega

theorem histOuts_eraseLog (hist : List Event) : Libc.histOuts (Event.eraseLog hist) = Libc.histOuts hist := by
  induction hist with
  | nil => rfl
  | cons ev hist ih =>
    cases ev <;> simp_all [Libc.histOuts, Event.eraseLog]

end VerifiedCC.Logic
