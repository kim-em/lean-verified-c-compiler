/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Program
import TrackerTheorems.Top.StartMem
import TrackerTheorems.Top.Headroom

/-!
# The fact is not vacuous

`Realizable` asks for one execution that calls `main` in and returns to
the top level, with no failed output call. It is built from the same
derivation the theorems read (`reach_main`): a derivation has a path to
its end (`Reach.run`) that chooses, at each waiting state, a step that
goes on, and at each other state, a step that keeps a property `G` of
the trace. Here `G` (`Good`) says every response so far reported no
error and every call out's witness is `0`: at a wait in `putchar` the
path takes `putchar`'s successful response (`putW_good`), which, with
the witness `0`, leaves no announcement in the empty range below it; at
a program state it takes the derivation's own step, with the witness of
a call out replaced by `0` (`step_extCall_zero`); and no state of the
derivation that is not a wait of `W` waits (`wait_envBad`: from every
waiting state the environment can break its contract). The startup is
`startMem`'s (`TrackerTheorems/Top/StartMem.lean`), with `main`'s block
at its grid address, and the call in is constructed (`callIn_step`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-! ### A path of a derivation -/

section
variable {σ ε : Type} {S : LTS σ ε} {I W Q : σ → Prop}

/-- **A derivation has a path to its end** along which `G` holds: at a
waiting state some step goes on (`hW`), and at any other state of the
derivation some step keeps `G` (`hS`, which may read that every step
from the state is the derivation's). -/
theorem Reach.run (G : σ → Prop)
    (hW : ∀ s, W s → I s → G s → ∃ l s', S.step s l s' ∧ ¬ (s' = s ∧ l = none) ∧ ¬ S.envBad s' ∧ G s')
    (hS : ∀ s, I s → G s → ¬ S.final s → (∃ l s', S.step s l s') → (∀ l s', S.step s l s' → Reach S I W Q s') →
      ∃ l s', S.step s l s' ∧ G s')
    {s : σ} (h : Reach S I W Q s) : G s → ∃ tr q, Star S s tr q ∧ Q q ∧ G q := by
  induction h with
  | done hq => exact fun hg => ⟨[], _, .refl _, hq, hg⟩
  | wait hw hi _ _ ih =>
    intro hg
    obtain ⟨l, s', hs, hn, he, hg'⟩ := hW _ hw hi hg
    obtain ⟨tr, q, hst, hq, hgq⟩ := ih l s' hs hn he hg'
    exact ⟨_, q, .step hs hst, hq, hgq⟩
  | step hi _ hf _ _ _ hex hk ih =>
    intro hg
    obtain ⟨l, s', hs, hg'⟩ := hS _ hi hg hf hex hk
    obtain ⟨tr, q, hst, hq, hgq⟩ := ih l s' hs hg'
    exact ⟨_, q, .step hs hst, hq, hgq⟩

end

/-! ### Steps of the open semantics -/

/-- An event that is neither a response nor a call out. -/
def Plain (ev : Event) : Prop := (∀ r ops, ev ≠ .extRet r ops) ∧ ∀ f args sp, ev ≠ .extCall f args sp

/-- The pending events of a state (`State.emit`), at every depth, are
plain. -/
def EmitOK : State → Prop
  | .emit evs t => (∀ ev ∈ evs, Plain ev) ∧ EmitOK t
  | _ => True

section
variable {L : Linked} {E : EnvSpec} {log : List Event}

/-- **From every waiting state the environment can break its
contract**: an allocation of no bytes (`EnvBadOps.allocBad`). -/
theorem wait_envBad (stk : List Frame) (m : Mem) :
    Step L E log (.wait stk m) (some (.envStep [.alloc 0 0])) .envWrong :=
  .envBad (Or.inl (.allocBad (.inl rfl)))

theorem volStep_plain {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m') : Plain ev := by
  cases h <;> simp [Plain]

theorem atomicVolStep_plain {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : AtomicVolStep L a r m ev r' m') :
    Plain ev := by
  cases h <;> (try cases ‹HitEv _ _ _ _ _ _ _›) <;> simp [Plain]

theorem volRMW_plain {T : Target} {es : Array EnumInfo} {P} {r r' : RExpr} {m m' : Mem} {evs : List Event}
    (h : VolRMW T es P r m evs r' m') : ∀ ev ∈ evs, Plain ev := by
  cases h <;> simp [Plain]

theorem volRMWReadEvs_plain {T : Target} {es : Array EnumInfo} {r : RExpr} {m : Mem} {evs : List Event} (h : VolRMWReadEvs T es r m evs) :
    ∀ ev ∈ evs, Plain ev := by
  rcases h with ⟨ev, hr, rfl⟩ | ⟨-, rfl⟩
  · cases hr; simp [Plain]
  · simp

/-- The steps from a state of pending events. -/
theorem step_from_emit {evs : List Event} {t s' : State} {l : Option Event} (h : Step L E log (.emit evs t) l s') :
    (∃ ev evs', evs = ev :: evs' ∧ l = some ev ∧ s' = .emit evs' t) ∨ (evs = [] ∧ l = none ∧ s' = t) := by
  cases h with
  | emitCons => exact .inl ⟨_, _, rfl, rfl, rfl⟩
  | emitNil => exact .inr ⟨rfl, rfl, rfl⟩

/-- A step to a state of pending events: the next of them, or a step
that makes plain ones. -/
theorem step_to_emit {s t : State} {evs : List Event} {l : Option Event} (h : Step L E log s l (.emit evs t)) :
    (∃ ev, s = .emit (ev :: evs) t) ∨ s = .emit [] (.emit evs t) ∨ ((∀ ev ∈ evs, Plain ev) ∧ EmitOK t) := by
  generalize ht : State.emit evs t = s' at h
  cases h with
  | call _ hcs _ => cases hcs <;> cases ht
  | emitCons => cases ht; exact .inl ⟨_, rfl⟩
  | emitNil => cases ht; exact .inr (.inl rfl)
  | volRMW _ _ hv => cases ht; exact .inr (.inr ⟨volRMW_plain hv, trivial⟩)
  | volRMWReadConflictUB _ _ hv =>
    cases ht; exact .inr (.inr ⟨fun ev he => volRMW_plain hv ev (List.mem_of_mem_take he), trivial⟩)
  | asmVolRMWConflictUB _ _ hv | asmVolRMWConflictTmpsUB _ _ hv =>
    cases ht; exact .inr (.inr ⟨fun ev he => volRMW_plain hv ev (List.mem_of_mem_take he), trivial⟩)
  | volRMWUB _ _ _ _ hr => cases ht; exact .inr (.inr ⟨volRMWReadEvs_plain hr, trivial⟩)
  | _ => first | cases ht | (split at ht <;> cases ht)

/-- A step keeps the pending events plain. -/
theorem emitOK_step {s s' : State} {l : Option Event} (h : Step L E log s l s') (he : EmitOK s) : EmitOK s' := by
  cases s' with
  | emit evs t =>
    rcases step_to_emit h with ⟨ev, rfl⟩ | rfl | h'
    · exact ⟨fun x hx => he.1 x (List.mem_cons_of_mem _ hx), he.2⟩
    · exact he.2
    · exact h'
  | _ => trivial

/-- A response is made only from a waiting state, or as a pending event. -/
theorem step_extRet {s s' : State} {r : Option AbiVal} {ops : List EnvOp}
    (h : Step L E log s (some (.extRet r ops)) s') : (∃ stk m, s = .wait stk m) ∨ ∃ evs t, s = .emit evs t := by
  cases h with
  | call _ hcs _ => cases hcs
  | vol _ _ hv => exact absurd rfl ((volStep_plain hv).1 _ _)
  | atomicVol _ _ hv => exact absurd rfl ((atomicVolStep_plain hv).1 _ _)
  | emitCons => exact .inr ⟨_, _, rfl⟩
  | _ => exact .inl ⟨_, _, rfl⟩

/-- **A call out's witness is any**: the same step with the witness `0`. -/
theorem step_extCall_zero {s s' : State} {f : String} {abis : List AbiVal} {sp : Nat}
    (hnw : ∀ stk m, s ≠ .wait stk m) (hne : ∀ evs t, s ≠ .emit evs t)
    (h : Step L E log s (some (.extCall f abis sp)) s') :
    Step L E log s (some (.extCall f abis 0)) s' := by
  cases h with
  | call hc hcs hr =>
    cases hcs with
    | external h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ =>
      exact .call hc (.external h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆) hr
    | externalMem h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ =>
      exact .call hc (.externalMem h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁) hr
  | vol _ _ hv => exact absurd rfl ((volStep_plain hv).2 _ _ _)
  | atomicVol _ _ hv => exact absurd rfl ((atomicVolStep_plain hv).2 _ _ _)
  | emitCons => exact absurd rfl (hne _ _)
  | _ => exact absurd rfl (hnw _ _)

end

/-! ### The property kept along the path -/

/-- Every response of the trace reported no error, and every call out's
witness is `0`. -/
def TrGood (tr : List Event) : Prop :=
  (∀ r ops, Event.extRet r ops ∈ tr → reportsError r = false) ∧ ∀ f args sp, Event.extCall f args sp ∈ tr → sp = 0

/-- `TrGood`, and the pending events are plain. -/
def Good (c : State × List Event) : Prop := TrGood c.2 ∧ EmitOK c.1

/-- A failed output call is a response that reports an error. -/
theorem scan_snd_true : ∀ {pend : List String} {tr : List Event}, (scan pend tr).2 = true →
    ∃ r ops, Event.extRet r ops ∈ tr ∧ reportsError r = true
  | _, [], h => by simp [scan] at h
  | pend, e :: tr, h => by
    have ih : ∀ p : List String, (scan p tr).2 = true → ∃ r ops, Event.extRet r ops ∈ e :: tr ∧ reportsError r = true :=
      fun p hp => (scan_snd_true hp).imp fun r ⟨ops, hm, hr⟩ => ⟨ops, List.mem_cons_of_mem _ hm, hr⟩
    cases e <;> cases pend <;> simp only [scan] at h <;> try exact ih _ h
    case extRet.cons r ops f pend =>
      split at h
      · split at h
        · exact ⟨r, ops, List.mem_cons_self, ‹_›⟩
        · exact ih _ h
      · exact ih _ h

theorem not_outFailed {tr : List Event} (h : ∀ r ops, Event.extRet r ops ∈ tr → reportsError r = false) :
    ¬ OutFailed tr := fun hf => by
  obtain ⟨r, ops, hm, hr⟩ := scan_snd_true hf
  rw [h r ops hm] at hr; cases hr

theorem trGood_snoc {tr : List Event} (hg : TrGood tr) {ev : Event}
    (h₁ : ∀ r ops, ev = .extRet r ops → reportsError r = false) (h₂ : ∀ f args sp, ev = .extCall f args sp → sp = 0) :
    TrGood (tr ++ [ev]) := by
  refine ⟨fun r ops hm => ?_, fun f args sp hm => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact hg.1 r ops hm
    · exact h₁ r ops (List.mem_singleton.1 hm).symm
  · rcases List.mem_append.1 hm with hm | hm
    · exact hg.2 f args sp hm
    · exact h₂ f args sp (List.mem_singleton.1 hm).symm

theorem trGood_plain {tr : List Event} (hg : TrGood tr) {ev : Event} (hp : Plain ev) : TrGood (tr ++ [ev]) :=
  trGood_snoc hg (fun r ops he => absurd he (hp.1 r ops)) (fun f args sp he => absurd he (hp.2 f args sp))

/-- **At a wait in `putchar`, its successful response goes on**, and
keeps `Good`: with the witness `0` the return leaves no announcement in
the range below it (`Mem.not_envMeets_zero`). -/
theorem putW_good {L : Linked} {syms : String → Nat} {A : Nat → Prop} {c : State × List Event}
    (hsz : ∀ es, scalarSize L.target es (.int .int) = some 4) (hw : PutW c) (hg : Good c) :
    ∃ l c', (openLTS L (envOf {} L syms A)).step c l c' ∧ ¬ (c' = c ∧ l = none) ∧
      ¬ (openLTS L (envOf {} L syms A)).envBad c' ∧ Good c' := by
  obtain ⟨⟨cv, hist, rt, fp, c', k, a, stk, m, hs, hrt⟩, p, cv', sp, hp⟩ := hw
  rcases c with ⟨s, lg⟩
  simp only at hs hp; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  obtain ⟨v, hof⟩ : ∃ v, ExtRetVal L m a rt (some (.mk 32 ((cv.truncate 8).zeroExtend 32))) m v :=
    ⟨_, by unfold ExtRetVal; rw [if_neg (by rw [hrm]; decide), hrt]; exact .val (OfAbi.int (n := 4) (by decide) rfl (hsz _))⟩
  have hbr : ¬ RetBreach (p ++ [.extCall "putchar" [.mk 32 cv'] 0]) m := by
    unfold RetBreach activeCalls
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ActiveCall.next]
    split
    · rename_i h; split at h
      · cases h; exact Mem.not_envMeets_zero _ _
      · cases h
    · exact id
  refine ⟨some (.extRet _ _), (_, _), ⟨.extRet (r := some (.mk 32 ((cv.truncate 8).zeroExtend 32))) (ops := [.output 1 (cv.truncate 8)])
    ?_ (.output .nil) hof .here hbr, rfl⟩, by simp, by simp [openLTS], ?_⟩
  · rw [envOf_contract]
    show Libc.putchar.allowed _ _ _ _ _ _ _
    exact ⟨cv, rfl, _, _, rfl, .inl ⟨rfl, rfl⟩⟩
  · refine ⟨trGood_snoc hg.1 (fun r ops he => ?_) (fun _ _ _ he => by cases he), trivial⟩
    simp only [Event.extRet.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [reportsError, BitVec.msb_setWidth]

/-- **A program step keeps `Good`**, from a state that does not wait:
the step itself, or, for a call out, the same step with the witness
`0` (`step_extCall_zero`); a response is never one (`step_extRet`). -/
theorem good_step {L : Linked} {E : EnvSpec} {c : State × List Event} (hg : Good c)
    (hnw : ∀ stk m, c.1 ≠ .wait stk m) {l : Option Event} {c' : State × List Event}
    (hs : (openLTS L E).step c l c') : ∃ l c', (openLTS L E).step c l c' ∧ Good c' := by
  rcases c with ⟨s, lg⟩; rcases c' with ⟨s', lg'⟩
  obtain ⟨hs, hl⟩ := hs
  simp only at hs hl hnw; subst hl
  by_cases hem : ∃ evs t, s = .emit evs t
  · obtain ⟨evs, t, rfl⟩ := hem
    rcases step_from_emit hs with ⟨ev, evs', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, (_, _), ⟨hs, rfl⟩, trGood_plain hg.1 (hg.2.1 ev List.mem_cons_self),
        fun x hx => hg.2.1 x (List.mem_cons_of_mem _ hx), hg.2.2⟩
    · exact ⟨_, (_, _), ⟨hs, rfl⟩, by simpa using hg.1, hg.2.2⟩
  · have hne : ∀ evs t, s ≠ .emit evs t := fun evs t h => hem ⟨evs, t, h⟩
    rcases l with _ | ev
    · exact ⟨_, (_, _), ⟨hs, rfl⟩, by simpa using hg.1, emitOK_step hs hg.2⟩
    · by_cases hc : ∃ f abis sp, ev = .extCall f abis sp
      · obtain ⟨f, abis, sp, rfl⟩ := hc
        have hs0 := step_extCall_zero hnw hne hs
        exact ⟨_, (_, _), ⟨hs0, rfl⟩,
          trGood_snoc hg.1 (fun _ _ h => by cases h) (fun _ _ _ h => by cases h; rfl), emitOK_step hs0 hg.2⟩
      · have hr : ∀ r ops, ev ≠ .extRet r ops := by
          rintro r ops rfl
          rcases step_extRet hs with ⟨stk, m, h⟩ | ⟨evs, t, h⟩
          · exact hnw _ _ h
          · exact hne _ _ h
        exact ⟨_, (_, _), ⟨hs, rfl⟩, trGood_plain hg.1 ⟨hr, fun f a sp h => hc ⟨f, a, sp, h⟩⟩, emitOK_step hs hg.2⟩

/-- **The program states of a derivation keep `Good`**: a waiting state
is none of them, since from it the environment can break its contract
(`wait_envBad`), which only a state of `W` or `Q` survives. -/
theorem good_node {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop}
    (hQ : ∀ lg, ¬ Q (.envWrong, lg)) (hW : ∀ lg, ¬ W (.envWrong, lg)) (c : State × List Event) (_ : I c)
    (hg : Good c) (_ : ¬ (openLTS L E).final c) (hex : ∃ l c', (openLTS L E).step c l c')
    (hk : ∀ l c', (openLTS L E).step c l c' → Reach (openLTS L E) I W Q c') :
    ∃ l c', (openLTS L E).step c l c' ∧ Good c' := by
  obtain ⟨l, c', hs⟩ := hex
  by_cases hw : ∃ stk m, c.1 = .wait stk m
  · exfalso
    obtain ⟨stk, m, h⟩ := hw
    rcases c with ⟨s, lg⟩
    simp only at h; subst h
    cases hk _ (.envWrong, lg ++ [.envStep [.alloc 0 0]]) ⟨wait_envBad stk m, rfl⟩ with
    | done hq => exact hQ _ hq
    | wait hw' => exact hW _ hw'
    | step _ _ _ he => exact he trivial
  · exact good_step hg (fun stk m h => hw ⟨stk, m, h⟩) hs

/-! ### The execution -/

variable {units : List Ast.Program} {output : String} (F : Facts units output)
include F

/-- **The fact is not vacuous**: from `startMem`, with every name at
`main`'s grid address, the environment calls `main` in with no
operations, the path of `reach_main`'s derivation that takes
`putchar`'s successful responses reaches `main`'s `return 0`
(`Reach.run`), and `main` returns to the top level. -/
theorem realizable (os : List Compile.Opts) (ho : UnitOpts os units) : Realizable (linkOf units os) {} := by
  have hwf := F.wf os ho
  have hcl : StartupClass (linkOf units os) := (F.worldFits os ho).2.2.1
  have hm := startMem_init hwf hcl
  obtain ⟨-, -, -, -, -, -, hmain, -⟩ := mainFits F ho
  obtain ⟨b, hb⟩ := List.getElem?_of_mem hmain
  obtain ⟨blk, hblk, hadr, hsh, -, hal⟩ := startMem_ext hb rfl
  have hmo : (linkOf units os).objDecls ⟨none, "main"⟩ = [] := by
    rcases hwf.oneKind _ hmain with h | h
    · exact h
    · have := F.mainDefs os ho; unfold Linked.funDefs at this; rw [h] at this; cases this
  obtain ⟨blk₀, hb₀, -, -, -, -, -, hk₀⟩ := init_fn hm hb hmo
  rw [hblk] at hb₀; cases hb₀
  have hku : blk.kind = .function (some F.mainUnit) "main" := by
    rcases hk₀ with ⟨u₀, f₀, body₀, hd₀, hk⟩ | ⟨hd₀, -⟩
    · rw [F.mainDefs os ho] at hd₀; cases hd₀; exact hk
    · rw [F.mainDefs os ho] at hd₀; cases hd₀
  obtain ⟨hret, hpar, -, hvar, hcov⟩ := main_sig F ho
  have hrim : retInMem (linkOf units os).target ((linkOf units os).comps F.mainUnit) ((linkOf units os).enums F.mainUnit) F.mainDecl.type.ret.ty = false := by
    revert hret; cases F.mainDecl.type.ret.ty <;> simp [CType.nonAtomic, retInMem]
  have hok := F.memOK_start os ho hm (cs := (startMem (linkOf units os)).constraints)
    (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed
  let syms : String → Nat := fun _ => gridAddr b
  let A : Nat → Prop := fun _ => False
  -- The call in.
  have hs₁ : Step (linkOf units os) (envW units os syms A) [] (.wait [] (startMem (linkOf units os)))
      (some (.callIn (gridAddr b) [] [] 0 0))
      (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) []
        (startMem (linkOf units os))) := by
    refine .callIn ?_ ⟨b, blk, "main", hblk, hal, hsh, hadr, hku, F.mainDef os ho, hvar⟩ hcov .nil
      (.scalar hrim (by rw [hpar]; exact .nil)) F.vol (by rw [hpar]; exact .nil) (Mem.not_envMeets_zero _ _)
    simp [ContractOK, envW_topLevel, hostedW_callIn, Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog,
      Libc.NoReads, Libc.NoAllocs, syms]
    exact VerifiedCC.Proof.CStep.histViewOf_eq_nil.2 rfl
  have hnr : Libc.NoReads ([] : List EnvOp) := by simp [Libc.NoReads]
  have hR := reach_main F ho (A := A) (syms := syms) (f := gridAddr b) (ops := []) (lo := 0) (top := 0)
      (F.start os ho A hm (fun _ => ⟨startMem_headroom hwf hcl, fun _ h => by cases h⟩) hok (.nil (A := A)) hnr) (hok.envOps (.nil (A := A)) hnr)
  have hg₀ : Good (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) []
      (startMem (linkOf units os)),
      [.callIn (gridAddr b) [] [] 0 0]) := ⟨⟨by simp, by simp⟩, trivial⟩
  obtain ⟨tr, q, hst, ⟨evs, m₂, k, a, rfl, hw, ha, hd, hok₂⟩, hgq⟩ :=
    Reach.run Good (fun c hw _ hg => putW_good (fun _ => rfl) hw hg)
      (good_node (fun lg ⟨_, _, _, _, h, _⟩ => by cases h)
        (fun lg ⟨⟨_, _, _, _, _, _, _, _, _, h, _⟩, _⟩ => by cases h)) hR hg₀
  have htr : evs = tr := by
    have := star_log hst
    simpa using this
  subst htr
  have hty : a.fn.type.ret.ty.nonAtomic = .int .int := by rw [ha]; exact hret
  have hta : ToAbiRet (linkOf units os) ((linkOf units os).comps a.unit) ((linkOf units os).enums a.unit) m₂
      a.fn.type.ret.ty.nonAtomic (.int 0) m₂ (some (.mk 32 0)) := by
    rw [hty]; exact .val (.int (n := 4) rfl)
  have hxc : (m₂.freeAll k.scopes).ExposeClosure [.int 0] (m₂.freeAll k.scopes) :=
    .done fun b blk' hr hb' => hok₂.envClosed b blk' (reachable_ints hr) hb'
  obtain ⟨sn, hsn⟩ := VerifiedCC.Proof.CStep.snapOK_exists hok₂.minv
  have hrs : (openLTS (linkOf units os) (envW units os syms A)).step (.ret (.int 0) k a [] m₂, [.callIn (gridAddr b) [] [] 0 0] ++ evs)
      (some (.retOut (some (.mk 32 0)) sn)) (.wait [] (m₂.freeAll k.scopes).recordRet,
        [.callIn (gridAddr b) [] [] 0 0] ++ evs ++ [.retOut (some (.mk 32 0)) sn]) :=
    ⟨.retOut (fun _ _ _ _ _ h => nomatch h) hd hta hxc (.done hok₂.sharedResolved) hsn, rfl⟩
  refine ⟨A, (.wait [] (startMem (linkOf units os)), []), syms, _, _,
    ⟨hwf, rfl, _, hm, .inl ⟨F.startupOK os ho _, rfl⟩⟩, ?_, ?_,
    Star.step ⟨hs₁, rfl⟩ (hst.trans (Star.single hrs)), ⟨_, rfl⟩, ?_, ?_⟩
  · intro m hm' s hs
    simp only [State.wait.injEq] at hm'
    obtain ⟨-, rfl⟩ := hm'
    have hs' : s = "main" := by simpa [World.names] using hs
    subst hs'
    exact ⟨b, blk, hb, hblk, hadr⟩
  · intro _ m hm'
    simp only [State.wait.injEq] at hm'
    obtain ⟨-, rfl⟩ := hm'
    exact startMem_headroom hwf hcl
  · exact ⟨[.callIn (gridAddr b) [] [] 0 0] ++ evs, some (.mk 32 0), sn, by simp⟩
  · have hp : Plain (.retOut (some (.mk 32 0)) sn) := ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    have := trGood_plain hgq.1 hp
    exact not_outFailed (by simpa using this.1)

end TrackerTheorems.Top
