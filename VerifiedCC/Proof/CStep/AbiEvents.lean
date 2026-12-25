/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# The ABI relation's C events are never made by the units

Decision 50 (docs/design/ABI-MATCH.md, section 4) gives the C semantics
three things that only the environment, or no one, produces:

* `AbiVal.unread`, an argument the environment did not pass. No
  conversion to an ABI value makes one (`ToAbi.not_unread`,
  `VolAbi.not_unread`), and none is read into a value (`OfAbi.not_unread`),
  so no value the units store, pass or return is one. The environment's
  other values (a return's result, an `asm` block's outputs) are never
  one either: a response carrying one is impossible (`RetShape`,
  `AsmViolation`), and a permitted one is read (`OfAbiRet`, `OfAbiList`).
  A call in that passes one is the environment's violation.
* `Event.forbidden`, the source side of a forbidden target access. No
  step from a state whose pending events are the units' (`EmitsOK`)
  makes it, so no trace of the source from its initial states has it (a
  step from a `State.emit` holding a pending `forbidden`, which no
  execution from startup reaches, would).
* `Event.callInUncovered`, a call in to a definition outside the ABI
  relation's domain. Only `Step.envBad` makes it, and the execution ends
  there, in `.envWrong`.

`Step.abiEvents` states these for one step, with `State.EmitsOK`, the
invariant that the events a multi-event step leaves pending
(`State.emit`) are the units'. `openLTS_abiEvents` lifts them to every
finite execution of the open semantics from its initial states.

`OfAbi.shape` and `OfAbiList.shapes` state the coherence of the shape
rule (`CallInShape`, `RetShape`) with the conversions: a value read from
the environment has the shape of its type, so the shape rule never makes
a response that the rules accept impossible.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem

/-- The shape rule for a return is decidable, for tests. -/
instance RetShape.decidable (L : Linked) (stk : List Frame) (r : Option AbiVal) : Decidable (RetShape L stk r) := by
  unfold RetShape
  split
  · infer_instance
  · split <;> infer_instance
  · infer_instance

/-! ### Coverage -/

/-- A definition with a parameter whose passed type is no scalar of the
slice is not covered. -/
theorem DefCovered.of_param {T cs es ft body q} (hq : q ∈ body.params.toList)
    (h : abiScalar T es q.incoming.ty = false) : DefCovered T cs es ft body = false := by
  simp only [DefCovered, Bool.and_eq_false_iff, List.all_eq_false]
  exact .inr ⟨q, hq, by simp [h]⟩

/-- A definition with a parameter of enumerated type that no rule binds
(no chunk in the unit's table) is not covered. -/
theorem DefCovered.enumParams {T cs es ft body} (h : EnumParams T es body) : DefCovered T cs es ft body = false := by
  obtain ⟨q, hq, e, he, hc⟩ := h
  simp only [DefCovered, Bool.and_eq_false_iff, List.all_eq_false]
  exact .inr ⟨q, hq, by simp [isEnum, he, hc]⟩

/-- No step enters, or is undefined at, a call in to a definition that is
not covered: the step's covered target is in `m` or in a memory after
the operations (`m' = m ∨ m.EnvOps … m'`). For which memory each rule
uses, see `Step.callIn`, `Step.callInVol`, `Step.callInUB` and
`Step.envPlaceUB` (issue #487). -/
theorem Step.callIn_covered {L E log stk m f args ops lo top s}
    (h : Step L E log (.wait stk m) (some (.callIn f args ops lo top)) s)
    (hs : s ≠ .envWrong) : ∃ m' u d body, (m' = m ∨ m.EnvOps (E.area log) ops m') ∧ CallInTarget L m' f u d body ∧
      DefCovered L.target (L.comps u) (L.enums u) d.type body = true := by
  cases h with
  | callIn _ ht hc hops => exact ⟨_, _, _, _, .inr hops, ht, hc⟩
  | callInVol _ ht hc hops => exact ⟨_, _, _, _, .inr hops, ht, hc⟩
  | callInUB _ ht hc hops => exact ⟨_, _, _, _, .inr hops, ht, hc⟩
  | envPlaceUB _ _ hr => obtain ⟨_, _, _, ht, hc, -⟩ := hr; exact ⟨_, _, _, _, .inl rfl, ht, hc⟩
  | envBad => exact absurd rfl hs
  | asmBad => exact absurd rfl hs

/-! ### Conversions -/

theorem ToAbi.not_unread {T cs es m t v m' a} (h : ToAbi T cs es m t v m' a) : a.isUnread = false := by
  induction h <;> simp_all [AbiVal.isUnread]

theorem VolAbi.not_unread {T es m t v m' a} (h : VolAbi T es m t v m' a) : a.isUnread = false := by
  induction h <;> first | rfl | assumption

theorem ToAbiList.not_unread {T cs es m vs m' as} (h : ToAbiList T cs es m vs m' as) :
    ∀ a ∈ as, a.isUnread = false := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ha.not_unread
    · exact ih a hm

theorem ToAbiRet.not_unread {L : Linked} {cs es m t v m' r} (h : ToAbiRet L cs es m t v m' r) :
    ∀ a ∈ r, a.isUnread = false := by
  cases h with
  | val ha => intro a hm; cases hm; exact ha.not_unread
  | _ => intro a hm; cases hm <;> rfl

theorem OfAbi.not_unread {T cs es m t s w m' v} : ¬ OfAbi T cs es m t (.unread s w) m' v := by
  intro h
  generalize ha : AbiVal.unread s w = a at h
  induction h <;> simp_all

/-- A value read from the environment has the shape of its type. -/
theorem OfAbiList.not_unread {T cs es m ts as m' vs} (h : OfAbiList T cs es m ts as m' vs) :
    ∀ a ∈ as, a.isUnread = false := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · cases a <;> first | rfl | exact absurd h OfAbi.not_unread
    · exact ih a ha

theorem OfAbiRet.not_unread {L : Linked} {cs es m t r m' v} (h : OfAbiRet L cs es m t r m' v) :
    ∀ a ∈ r.toList, a.isUnread = false := by
  cases h with
  | void => simp
  | val h =>
    intro b hb
    simp only [Option.toList_some, List.mem_singleton] at hb
    subst hb
    cases b <;> first | rfl | exact absurd h OfAbi.not_unread

/-- An external call's result (`ExtRetVal`) is never `unread`. -/
theorem ExtRetVal.not_unread {L : Linked} {m a rt r m' v} (h : ExtRetVal L m a rt r m' v) :
    ∀ x ∈ r.toList, x.isUnread = false := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨⟨w, rfl⟩, -⟩ := h
    simp [AbiVal.isUnread]
  · exact OfAbiRet.not_unread h

/-- The shape rule refuses an `unread` result. -/
theorem RetShape.not_unread {L : Linked} {stk r} (h : RetShape L stk r) : ∀ a ∈ r.toList, a.isUnread = false := by
  cases r with
  | none => simp
  | some a =>
    simp only [Option.toList_some, List.mem_singleton, forall_eq]
    cases a <;> first | rfl | (unfold RetShape at h; exact h.elim)

theorem OfAbi.shape {T cs es m t a m' v} (h : OfAbi T cs es m t a m' v) : tyShape T cs es t = some a.shape := by
  induction h with
  | int hk hb hs =>
    have hs' : scalarSize T #[] (.int _) = some _ := hs
    simp [tyShape, abiWidth, hk, hb, hs', AbiVal.shape]
  | bool => rfl
  | ptr | funPtr => rfl
  | f32 hf | f64 hf => simp [tyShape, hf, AbiVal.shape]
  | agg hs => simp [tyShape, hs, AbiVal.shape]
  | enum he hc _ ih => simpa [tyShape, he, hc] using ih

/-- The arguments read from the environment have the shapes of the
parameter types. -/
theorem OfAbiList.shapes {T cs es m ts as m' vs} (h : OfAbiList T cs es m ts as m' vs) :
    ts.map (tyShape T cs es) = as.map (fun a => some a.shape) := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp [ha.shape, ih]

/-! ### Events -/

/-- The ABI values an event carries, but a call in's arguments: the
arguments of a call out, the result of a return to the environment, a
volatile access's value (both the old and the new value of a volatile
atomic exchange, `volRMW`), what an `asm` block receives, the result of a
return from the environment and an `asm` block's outputs. Only a call
in's arguments may be `unread` (`AbiVal.isUnread`). -/
def Event.abiVals : Event → List AbiVal
  | .extCall _ args _ => args
  | .retOut v _ => v.toList
  | .vol _ _ v => [v]
  | .volRMW _ o n => [o, n]
  | .asm _ ins => ins.filterMap id
  | .extRet r _ => r.toList
  | .asmRet outs _ _ => outs
  | _ => []

/-- An event the units make: not `forbidden`, not `callInUncovered`, and
with none of their values `unread`. -/
def Event.UnitOK (ev : Event) : Prop :=
  ev ≠ .forbidden ∧ (∀ fa ops, ev ≠ .callInUncovered fa ops) ∧ ∀ a ∈ ev.abiVals, a.isUnread = false

/-- The events a multi-event step left pending are the units'. -/
def State.EmitsOK : State → Prop
  | .emit evs s => (∀ ev ∈ evs, ev.UnitOK) ∧ s.EmitsOK
  | _ => True

theorem Event.vol_unitOK {w addr v} (hv : v.isUnread = false) : (Event.vol w addr v).UnitOK :=
  ⟨by simp, by simp, by simpa [Event.abiVals] using hv⟩

theorem VolStep.unitOK {L a r m ev r' m'} (h : VolStep L a r m ev r' m') : ev.UnitOK := by
  cases h with
  | load _ _ _ _ _ hv => exact Event.vol_unitOK hv.not_unread
  | store _ _ _ _ _ _ hv => exact Event.vol_unitOK hv.not_unread

theorem AtomicVolStep.unitOK {L a r m ev r' m'} (h : AtomicVolStep L a r m ev r' m') : ev.UnitOK := by
  cases h with
  | load _ _ _ hv => exact Event.vol_unitOK hv.not_unread
  | store _ _ _ hv => exact Event.vol_unitOK hv.not_unread
  | exchange _ _ _ h₁ h₂ =>
    exact ⟨by simp, by simp, by simp [Event.abiVals, h₁.not_unread, h₂.not_unread]⟩
  | hitLoad _ _ he => cases he with | load _ _ hv => exact Event.vol_unitOK hv.not_unread
  | hitStore _ _ he => cases he with | store _ _ hv => exact Event.vol_unitOK hv.not_unread
  | hitExchange _ _ he =>
    cases he with | exchange _ _ h₁ h₂ => exact ⟨by simp, by simp, by simp [Event.abiVals, h₁.not_unread, h₂.not_unread]⟩
  | hitRMW _ _ he =>
    cases he with | rmw _ h₁ h₂ => exact ⟨by simp, by simp, by simp [Event.abiVals, h₁.not_unread, h₂.not_unread]⟩
  | hitCas _ _ he =>
    cases he with
    | casOk _ h₁ h₂ => exact ⟨by simp, by simp, by simp [Event.abiVals, h₁.not_unread, h₂.not_unread]⟩
    | casFail _ h₁ => exact ⟨by simp, by simp, by simp [Event.abiVals, h₁.not_unread]⟩

theorem VolRMW.unitOK {es : Array LeanCFrontend.Ast.EnumInfo} {T P r m evs r' m'} (h : VolRMW T es P r m evs r' m') : ∀ ev ∈ evs, ev.UnitOK := by
  cases h <;>
  · intro ev hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact Event.vol_unitOK (VolAbi.not_unread (by assumption))

theorem VolRMWRead.unitOK {es : Array LeanCFrontend.Ast.EnumInfo} {T r m ev} (h : VolRMWRead T es r m ev) : ev.UnitOK := by
  obtain ⟨_, _, _, _, hv⟩ := h
  exact Event.vol_unitOK hv.not_unread

theorem VolRMWReadEvs.unitOK {es : Array LeanCFrontend.Ast.EnumInfo} {T r m evs} (h : VolRMWReadEvs T es r m evs) : ∀ ev ∈ evs, ev.UnitOK := by
  rcases h with ⟨ev, hr, rfl⟩ | ⟨_, rfl⟩
  · simpa using hr.unitOK
  · simp

theorem AsmArgs.not_unread {T cs es m items m' ins vals rs ds xs ws roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds xs ws roots) : ∀ a ∈ ins.filterMap id, a.isUnread = false := by
  induction h with
  | nil => simp
  | outW _ _ _ _ _ _ _ ih => simpa using ih
  | outRW _ _ _ _ _ _ ha _ ih => simpa [ha.not_unread] using ih
  | outMem _ _ _ _ _ _ _ _ _ _ ih => simpa [AbiVal.isUnread] using ih
  | inVal _ _ ha _ ih => simpa [ha.not_unread] using ih
  | inMem _ _ _ _ _ _ _ ih => simpa [AbiVal.isUnread] using ih

theorem List.take_unitOK {evs : List Event} (h : ∀ ev ∈ evs, ev.UnitOK) (n : Nat) :
    ∀ ev ∈ evs.take n, ev.UnitOK := fun ev hm => h ev (List.mem_of_mem_take hm)

theorem CallStep.abiEvents {L E log e c k a stk m l s} (h : CallStep L E log e c k a stk m l s) :
    s.EmitsOK ∧ ∀ ev, l = some ev → ev.UnitOK := by
  cases h <;> simp_all [State.EmitsOK]
  case external hta _ _ _ _ =>
    refine ⟨by simp, by simp, ?_⟩
    simpa [Event.abiVals] using hta.not_unread
  case externalMem hta _ _ _ _ _ _ _ _ _ =>
    refine ⟨by simp, by simp, ?_⟩
    simpa [Event.abiVals, AbiVal.isUnread] using hta.not_unread

/-- **One step of the C semantics.** From a state whose pending events are
the units', a step reaches another; its event is never `forbidden`, no
value in it but a call in's arguments is `unread`, and a `callInUncovered` event ends
the execution in `.envWrong` (`Step.envBad`). -/
theorem Step.abiEvents {L E log s l s'} (h : Step L E log s l s') (hs : s.EmitsOK) :
    s'.EmitsOK ∧ ∀ ev, l = some ev → ev ≠ .forbidden ∧ (∀ a ∈ ev.abiVals, a.isUnread = false) ∧
      ∀ fa ops, ev = .callInUncovered fa ops → s' = .envWrong := by
  have unit : ∀ {ev : Event} {s' : State}, ev.UnitOK → ev ≠ .forbidden ∧ (∀ a ∈ ev.abiVals, a.isUnread = false) ∧
      ∀ fa ops, ev = .callInUncovered fa ops → s' = .envWrong :=
    fun h => ⟨h.1, h.2.2, fun fa ops he => absurd he (h.2.1 fa ops)⟩
  cases h
  all_goals try first
    | (refine ⟨trivial, ?_⟩; rintro _ ⟨⟩; done)
    | (refine ⟨trivial, ?_⟩; rintro _ ⟨⟩; refine ⟨?_, ?_, ?_⟩ <;> simp [Event.abiVals, AbiVal.isUnread]; done)
    | (refine ⟨trivial, ?_⟩; rintro _ ⟨⟩; exact unit (VolStep.unitOK ‹_›))
    | (refine ⟨trivial, ?_⟩; rintro _ ⟨⟩; refine ⟨by simp, ?_, by simp⟩; simp only [Event.abiVals]
       first | exact OfAbiRet.not_unread ‹_› | exact ExtRetVal.not_unread ‹_› | exact OfAbiList.not_unread ‹_›)
    | (refine ⟨trivial, ?_⟩; rintro _ ⟨⟩; exact unit (AtomicVolStep.unitOK ‹_›))
  case call =>
    obtain ⟨h₁, h₂⟩ := CallStep.abiEvents ‹_›
    exact ⟨h₁, fun ev he => unit (h₂ ev he)⟩
  case whileV | doV | forV =>
    refine ⟨?_, by rintro _ ⟨⟩⟩
    split <;> trivial
  case initVol =>
    exact ⟨trivial, by rintro _ ⟨⟩; exact unit (Event.vol_unitOK (VolAbi.not_unread ‹_›))⟩
  case retOut =>
    refine ⟨trivial, ?_⟩
    rintro _ ⟨⟩
    exact ⟨by simp, by simpa [Event.abiVals] using ToAbiRet.not_unread ‹_›, by simp⟩
  case retOutMem =>
    refine ⟨trivial, ?_⟩
    rintro _ ⟨⟩
    exact ⟨by simp, by simpa [Event.abiVals] using ToAbi.not_unread ‹_›, by simp⟩
  case asmEnter =>
    refine ⟨trivial, ?_⟩
    rintro _ ⟨⟩
    exact ⟨by simp, by simpa [Event.abiVals] using AsmArgs.not_unread ‹_›, by simp⟩
  case envPlaceUB =>
    rename_i ev ops hops _ hr _ _
    refine ⟨trivial, ?_⟩
    rintro _ ⟨⟩
    refine ⟨?_, ?_, fun fa ops' he => by subst he; simp [envRespOps] at hops⟩
    · rintro rfl; simp [envRespOps] at hops
    · cases ev with
      | extRet r ops => exact RetShape.not_unread hr.1
      | _ => simp_all [Event.abiVals, envRespOps]
  case envBad | asmBad =>
    rename_i ev hv
    refine ⟨trivial, ?_⟩
    rintro _ ⟨⟩
    refine ⟨?_, ?_, fun _ _ _ => rfl⟩
    · rintro rfl; exact hv
    · cases ev with
      | extRet r ops =>
        first | exact RetShape.not_unread hv.1 | simp [AsmViolation] at hv
      | asmRet outs ops l =>
        first | exact hv.1 | simp [EnvViolation] at hv
      | _ => simp_all [EnvViolation, AsmViolation, Event.abiVals]
  case emitCons =>
    rename_i ev evs _
    obtain ⟨hevs, hs⟩ := hs
    refine ⟨⟨fun e he => hevs e (List.mem_cons_of_mem _ he), hs⟩, ?_⟩
    rintro _ ⟨⟩
    exact unit (hevs ev List.mem_cons_self)
  case emitNil => exact ⟨hs.2, by rintro _ ⟨⟩⟩
  case volRMW =>
    exact ⟨⟨VolRMW.unitOK ‹_›, trivial⟩, by rintro _ ⟨⟩⟩
  case volRMWReadConflictUB | asmVolRMWConflictUB | asmVolRMWConflictTmpsUB =>
    exact ⟨⟨List.take_unitOK (VolRMW.unitOK ‹_›) 1, trivial⟩, by rintro _ ⟨⟩⟩
  case volRMWUB =>
    exact ⟨⟨VolRMWReadEvs.unitOK ‹_›, trivial⟩, by rintro _ ⟨⟩⟩

/-- Nothing steps from a contract violation. -/
theorem Step.not_envWrong {L E log l s'} : ¬ Step L E log .envWrong l s' := by
  intro h; cases h

theorem openLTS_star_envWrong {L E s tr s'} (h : Star (openLTS L E) s tr s') (hs : s.1 = .envWrong) :
    tr = [] ∧ s' = s := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h₁ _ =>
    have h₂ := h₁.1
    rw [hs] at h₂
    exact absurd h₂ Step.not_envWrong

theorem openLTS_star_abiEvents {L E s tr s'} (h : Star (openLTS L E) s tr s') (hs : s.1.EmitsOK) :
    (∀ ev ∈ tr, ev ≠ .forbidden ∧ ∀ a ∈ ev.abiVals, a.isUnread = false) ∧
      ∀ fa ops, .callInUncovered fa ops ∈ tr → s'.1 = .envWrong ∧ tr.getLast? = some (.callInUncovered fa ops) := by
  induction h with
  | refl => simp
  | @step s s₁ s'' l tr h₁ h₂ ih =>
    obtain ⟨hs₁, hl⟩ := h₁.1.abiEvents hs
    obtain ⟨ih₁, ih₂⟩ := ih hs₁
    refine ⟨fun ev hm => ?_, fun fa ops hm => ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨h₃, h₄, _⟩ := hl ev (Option.mem_toList.mp hm)
        exact ⟨h₃, h₄⟩
      · exact ih₁ ev hm
    · rcases List.mem_append.mp hm with hm | hm
      · have he := Option.mem_toList.mp hm
        obtain ⟨rfl, rfl⟩ := openLTS_star_envWrong h₂ ((hl _ he).2.2 fa ops rfl)
        subst he
        exact ⟨(hl _ rfl).2.2 fa ops rfl, by simp⟩
      · obtain ⟨h₃, h₄⟩ := ih₂ fa ops hm
        refine ⟨h₃, ?_⟩
        rw [List.getLast?_append, h₄]
        simp

/-- **No execution of the source makes the ABI relation's other events**
(decision 50, docs/design/ABI-MATCH.md, section 4). In every finite
execution of the open semantics from an initial state, no event is
`forbidden`, no value in an event but a call in's arguments is `unread`, and a
`callInUncovered` event is the last one, after which the execution is in
`.envWrong`: the environment's violation. -/
theorem openLTS_abiEvents {L E c₀ tr c} (h0 : openInit L c₀) (h : Star (openLTS L E) c₀ tr c) :
    (∀ ev ∈ tr, ev ≠ .forbidden ∧ ∀ a ∈ ev.abiVals, a.isUnread = false) ∧
      ∀ fa ops, .callInUncovered fa ops ∈ tr → c.1 = .envWrong ∧ tr.getLast? = some (.callInUncovered fa ops) := by
  refine openLTS_star_abiEvents h ?_
  obtain ⟨_, _, m, _, ⟨_, h₁⟩ | ⟨_, h₁⟩⟩ := h0 <;> rw [h₁] <;> trivial

end VerifiedCC.C
