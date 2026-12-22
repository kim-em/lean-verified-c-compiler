/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.OutWait
import TrackerTheorems.Run

/-!
# A pending output call, in the open semantics

From the waiting state of a pending output call (`printf`, `puts`,
`fputs`), in a closed memory whose admitted reads are settled
(`ReadsSettled`) and with no `_Noreturn` declaration of the function
linked (`hnr`), each step of an execution idles, breaks the contract, makes a
partial response (`envStep`), extending the call's history, or returns
(`reach_outWait`): the derivation covers idling for ever and a breach,
and gives the continuation for each return the semantics takes. The partial
responses are finitely many: each lowers a measure of the history
(`hμ`), as rule 8 of docs/design/TRACKER-THEOREMS.md section 4.1 gives
for the stdio contracts (each `envStep` writes at least one byte of the
call's text, `outs_lt`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

/-- A history of partial responses (`envStep`s) only. -/
def AllSteps (hist : List Event) : Prop := ∀ e ∈ hist, ∃ ops, e = .envStep ops

theorem AllSteps.nil : AllSteps [] := fun _ h => by cases h

theorem AllSteps.snoc {hist : List Event} (h : AllSteps hist) (ops : List EnvOp) :
    AllSteps (hist ++ [.envStep ops]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact h e he
  · simp at he; exact ⟨_, he⟩

/-- A history of partial responses is the `envStep`s of their operations. -/
theorem AllSteps.eq {hist : List Event} (h : AllSteps hist) : ∃ steps : List (List EnvOp), hist = steps.map .envStep := by
  induction hist with
  | nil => exact ⟨[], rfl⟩
  | cons e hist ih =>
    obtain ⟨ops, rfl⟩ := h e List.mem_cons_self
    obtain ⟨steps, rfl⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨ops :: steps, rfl⟩

/-- **The waits of a pending output call** (module documentation): with
the waiting states `W` and the invariant `P` of the trace, from the
history `hist` and the trace `log`, a derivation to the continuation
`hk` gives, for every return the contract allows after every sequence
of partial responses it allows whose value decodes (`OfAbiRet`) and
plugs into the caller (`PlugRet`): the derivation follows the returns
the semantics can take. -/
theorem reach_outWait {L : Linked} {E : EnvSpec} {P : List Event → Prop} {W Q : State × List Event → Prop}
    {f : String} {args : List AbiVal} {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {R : Nat → Prop} {log₀ : List Event} (μ : List Event → Nat)
    (hshape : ∀ std hl args' hist' V₀ V ev, (E.contract f).allowed std hl args' hist' V₀ V ev → IsResp ev)
    (hreads : ∀ hist ev ops, (E.contract f).allowed (L.profile a.unit).std
      (Event.eraseLog (m.histView (log₀ ++ hist))) args (Event.eraseLog hist) m.lastView m.sharedView ev →
      envRespOps ev = some ops → Libc.OutOps R ops)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true)
    (hcl : m.EnvClosed) (hnf : ReadsSettled m R)
    (hμ : ∀ hist ops, (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView (log₀ ++ hist)))
      args (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) → μ (hist ++ [.envStep ops]) < μ hist)
    (hW : ∀ hist, AllSteps hist → P (log₀ ++ hist) → W (.wait (.pending f args hist rt e c k a :: stk) m, log₀ ++ hist))
    (hP : ∀ hist ops, AllSteps hist → P (log₀ ++ hist) → (E.contract f).allowed (L.profile a.unit).std
      (Event.eraseLog (m.histView (log₀ ++ hist))) args (Event.eraseLog hist) m.lastView m.sharedView (.envStep ops) →
      P (log₀ ++ hist ++ [.envStep ops]))
    (hk : ∀ hist r ops m₂ v fp e', AllSteps hist → P (log₀ ++ hist) →
      (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView (log₀ ++ hist))) args
        (Event.eraseLog hist) m.lastView m.sharedView (.extRet r ops) →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v →
      PlugRet e (.hole fp) (.val v fp.settleCall) e' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.expr e' c k a stk m₂.popView, log₀ ++ hist ++ [.extRet r ops]))
    (hod : a.outDest = none := by rfl) :
    ∀ hist, AllSteps hist → P (log₀ ++ hist) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.wait (.pending f args hist rt e c k a :: stk) m, log₀ ++ hist) := by
  intro hist
  induction hn : μ hist using Nat.strongRecOn generalizing hist with
  | _ n ih =>
  intro hst hl
  refine .wait (hW hist hst hl) hl (by simp [openLTS]) fun l s' hs hn' he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases s' with ⟨s', lg'⟩
  simp only at hs hlog; subst hlog
  rcases step_outWait hshape (hreads hist) hnr hcl hnf hs with
    ⟨rfl, rfl⟩ | ⟨ev, rfl, rfl⟩ | ⟨ops, rfl, hal, rfl⟩ | ⟨r, ops, m₂, v, fp, e', rfl, hal, hof, hp, rfl⟩
  · exact absurd ⟨by simp, rfl⟩ hn'
  · exact absurd (by simp [openLTS]) he
  · have := ih _ (hn ▸ hμ _ _ hal) (hist ++ [.envStep ops]) rfl (hst.snoc ops) (by simpa using hP _ _ hst hl hal)
    simpa using this
  · -- No result temporary is pending (`hod`): the result is read as `OfAbiRet` reads it.
    have hof' : OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v := by
      unfold ExtRetVal at hof
      split at hof
      · obtain ⟨-, _, _, _, _, _, _, _, _, hp', -⟩ := hof
        rw [hod] at hp'; cases hp'
      · exact hof
    have ha : { a with outDest := none } = a := by cases a; cases hod; rfl
    rw [ha]
    simpa using hk _ _ _ _ _ _ _ hst hl hal hof' hp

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

theorem OutResp.eraseLog {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {ev : Event} : Libc.OutResp R ok bad text (Event.eraseLog hist) ev ↔ Libc.OutResp R ok bad text hist ev := by
  unfold Libc.OutResp; rw [histOuts_eraseLog]

theorem OutResp.outOps {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)} {hist : List Event}
    {ev : Event} {ops : List EnvOp} (h : Libc.OutResp R ok bad text hist ev) (he : envRespOps ev = some ops) :
    Libc.OutOps R ops := by
  unfold Libc.OutResp at h
  split at h
  · simp [envRespOps] at he; subst he; exact h.1
  · simp [envRespOps] at he; subst he; exact h.1
  · exact h.elim

/-- **The waits of a pending output call of the text `text`**: as
`reach_outWait`, where every response the contract allows is one of an
output call of `text` (`Libc.OutResp`), with the reads `R`. The
continuation is given for each return after each sequence of partial
responses. -/
theorem reach_outResp {L : Linked} {E : EnvSpec} {P : List Event → Prop} {W Q : State × List Event → Prop}
    {f : String} {args : List AbiVal} {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)}
    {log₀ : List Event}
    (hshape : ∀ std hl args' hist' V₀ V ev, (E.contract f).allowed std hl args' hist' V₀ V ev → IsResp ev)
    (hresp : ∀ hl hist ev, (E.contract f).allowed (L.profile a.unit).std hl args (Event.eraseLog hist) m.lastView
      m.sharedView ev → Libc.OutResp R ok bad text hist ev)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true)
    (hcl : m.EnvClosed) (hnf : ReadsSettled m R)
    (hW : ∀ steps : List (List EnvOp), P (log₀ ++ steps.map .envStep) →
      W (.wait (.pending f args (steps.map .envStep) rt e c k a :: stk) m, log₀ ++ steps.map .envStep))
    (hP : ∀ (steps : List (List EnvOp)) ops, P (log₀ ++ steps.map .envStep) →
      Libc.OutResp R ok bad text (steps.map .envStep) (.envStep ops) → P (log₀ ++ steps.map .envStep ++ [.envStep ops]))
    (hk : ∀ (steps : List (List EnvOp)) r ops m₂ v fp e', P (log₀ ++ steps.map .envStep) →
      Libc.OutResp R ok bad text (steps.map .envStep) (.extRet r ops) →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m rt.ty.nonAtomic r m₂ v →
      PlugRet e (.hole fp) (.val v fp.settleCall) e' →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr e' c k a stk m₂.popView, log₀ ++ steps.map .envStep ++ [.extRet r ops]))
    (hP₀ : P log₀) (hod : a.outDest = none := by rfl) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.wait (.pending f args [] rt e c k a :: stk) m, log₀) := by
  have := reach_outWait (P := P) (W := W) (Q := Q) (R := R) (log₀ := log₀)
    (fun hist => text.length - (Libc.histOuts hist).length) hshape
    (fun hist ev ops hal he => OutResp.outOps (hresp _ _ _ hal) he) hnr hcl hnf
    (fun hist ops hal => outs_lt (hresp _ _ _ hal))
    (fun hist hst hl => by obtain ⟨steps, rfl⟩ := hst.eq; exact hW steps hl)
    (fun hist ops hst hl hal => by obtain ⟨steps, rfl⟩ := hst.eq; exact hP steps ops hl (hresp _ _ _ hal))
    (fun hist r ops m₂ v fp e' hst hl hal hof hp => by
      obtain ⟨steps, rfl⟩ := hst.eq; exact hk steps r ops m₂ v fp e' hl (hresp _ _ _ hal) hof hp)
    hod [] .nil (by simpa using hP₀)
  simpa using this

end VerifiedCC.Logic
