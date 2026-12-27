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
the top level, with no failed output call. `realizable` builds it from
the call in at `main`'s address, with no operations, on `startMem`
(`TrackerTheorems/Top/StartMem.lean`, each symbol the world names at its
grid address, `gridSyms`, and the image area empty), the execution of
the facts (`GFacts.exec`, `ExecOK`) to a return of `main`, and that
return.

`GBase.exec_of_respond` builds such an execution from the same
derivation the theorems read (`reach_main`): a derivation has a path to
its end (`Reach.run`) that chooses, at each waiting state, a step that
goes on, and at each other state, a step that keeps a property `G` of
the state. Here `G` is `Good`, which says no output call of the trace
failed and every call out's witness is `0`, with a path property `Z` of
the row's choosing: at a waiting state of `main`'s derivation the path
takes the response the row gives for it (for a call of `putchar`, its
successful response, `putW_good`, and for a call of `getchar`, the
response of the world's input, `getW_good`, each of which, with the
witness `0`, leaves no announcement in the empty range below it); at a
program state it takes the derivation's own step, with the witness of a
call out replaced by `0` (`step_extCall_zero`), keeping the pending
events plain (`EmitOK`) and `Z`; and no state of the derivation other
than its waiting states waits (`wait_envBad`: from every waiting state
the environment can break its contract).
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

/-- An event that is not a response fails no output call. -/
theorem scan_single_notRet {e : Event} (he : ∀ r ops, e ≠ .extRet r ops) (pend : List String) :
    (scan pend [e]).2 = false := by
  cases e <;> cases pend <;> simp_all [scan]

/-- A response that reports no error fails no output call. -/
theorem scan_single_ok {v : Option AbiVal} {ops : List EnvOp} (hv : reportsError v = false) (pend : List String) :
    (scan pend [.extRet v ops]).2 = false := by
  cases pend <;> simp [scan, hv] <;> split <;> rfl

theorem not_outFailed_snoc {tr : List Event} (h : ¬ OutFailed tr) {e : Event} (he : (scan (stk [] tr) [e]).2 = false) :
    ¬ OutFailed (tr ++ [e]) := by
  unfold OutFailed at *
  rw [scan_append]
  simp only [Bool.not_eq_true] at h
  simp [h, he]

theorem trOK_snoc {tr : List Event} (hg : TrOK tr) {ev : Event} (h₁ : (scan (stk [] tr) [ev]).2 = false)
    (h₂ : ∀ f args sp, ev = .extCall f args sp → sp = 0) : TrOK (tr ++ [ev]) := by
  refine ⟨not_outFailed_snoc hg.1 h₁, fun f args sp hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · exact hg.2 f args sp hm
  · exact h₂ f args sp (List.mem_singleton.1 hm).symm

theorem trOK_plain {tr : List Event} (hg : TrOK tr) {ev : Event} (hp : Plain ev) : TrOK (tr ++ [ev]) :=
  trOK_snoc hg (scan_single_notRet hp.1 _) (fun f args sp he => absurd he (hp.2 f args sp))

/-- **At a wait in `putchar`, its successful response goes on**, and
keeps `Good`, for `putchar`'s contract, or the one that admits reads of
`stdout` (`Libc.putcharS`): with the witness `0` the return leaves no
announcement in the range below it (`Mem.not_envMeets_zero`). Whole-expression calls only (the call's hole is the
expression); see `LibWait` (`TrackerTheorems/Top/Heap.lean`) for calls at
any return position. -/
theorem putW_good {L : Linked} {E : EnvSpec} {c : State × List Event}
    (hE : E.contract "putchar" = Libc.putchar ∨ ∃ so, E.contract "putchar" = Libc.putcharS so)
    (hsz : ∀ es, scalarSize L.target es (.int .int) = some 4) (hw : PutW c) (hg : Good c) :
    ∃ l c', (openLTS L E).step c l c' ∧ ¬ (c' = c ∧ l = none) ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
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
  · rcases hE with h | ⟨so, h⟩ <;> rw [h]
    · exact ⟨cv, rfl, _, _, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨cv, rfl, _, _, rfl, fun op hop => .inl ⟨_, List.mem_singleton.1 hop⟩, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨trOK_snoc hg.1 (scan_single_ok (by simp [reportsError, BitVec.msb_setWidth]) _)
      (fun _ _ _ he => by cases he), trivial⟩

/-- **A state waiting in a call of `getchar`**, the call the last event
of the trace and its result type `int` as `rt.ty.nonAtomic`.
Whole-expression calls only: the suspended expression is exactly the
call's hole `.hole fp`; see `LibWait` (`TrackerTheorems/Top/Heap.lean`)
for calls at any return position. -/
def GetW (c : State × List Event) : Prop :=
  (∃ hist rt fp c' k a stk m, c.1 = .wait (.pending "getchar" [] hist rt (.hole fp) c' k a :: stk) m ∧
    rt.ty.nonAtomic = .int .int) ∧ ∃ p sp, c.2 = p ++ [.extCall "getchar" [] sp]

/-- A state waiting in a call of `getchar` waits in a pending call of
the library of a world that has `getchar`. -/
theorem getW_callW {W : World} (hW : LibFn.getchar ∈ W.libc) {c : State × List Event} (h : GetW c) : CallW W c := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, hs, -⟩, p, sp, hp⟩ := h
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, hs⟩, p, "getchar", _, _, [], by simpa using hp, ⟨.getchar, hW, rfl⟩, by simp⟩

/-- The pending calls after a trace's extension. -/
theorem stk_append (pend : List String) (p t : List Event) : stk pend (p ++ t) = stk (stk pend p) t := by
  induction p generalizing pend with
  | nil => rfl
  | cons e p ih => cases e <;> cases pend <;> simp [stk, ih]

/-- **At a wait in `getchar`, the response its contract fixes goes on**
(the next byte of the input, or `EOF` at its end), and keeps `Good`:
`getchar` is no output function, so its response fails no output call,
and with the witness `0` the return leaves no announcement in the range
below it (`Mem.not_envMeets_zero`). Whole-expression calls only (the call's hole is the
expression); see `LibWait` (`TrackerTheorems/Top/Heap.lean`) for calls at
any return position. -/
theorem getW_good {L : Linked} {E : EnvSpec} {c : State × List Event} {inp : List (BitVec 8)}
    (hE : E.contract "getchar" = Libc.getcharFrom inp)
    (hsz : ∀ es, scalarSize L.target es (.int .int) = some 4) (hw : GetW c) (hg : Good c) :
    ∃ l c', (openLTS L E).step c l c' ∧ ¬ (c' = c ∧ l = none) ∧ ¬ (openLTS L E).envBad c' ∧ Good c' := by
  obtain ⟨⟨hist, rt, fp, c', k, a, fs, m, hs, hrt⟩, p, sp, hp⟩ := hw
  rcases c with ⟨s, lg⟩
  simp only at hs hp; subst hs; subst hp
  have hsp : sp = 0 := hg.1.2 _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
  subst hsp
  have hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false := by
    revert hrt; cases rt.ty <;> simp [retInMem, CType.nonAtomic]
  have hof : ∀ v : BitVec 32, ∃ v', ExtRetVal L m a rt (some (.mk 32 v)) m v' := fun v =>
    ⟨_, by unfold ExtRetVal; rw [if_neg (by rw [hrm]; decide), hrt]; exact .val (OfAbi.int (n := 4) (by decide) rfl (hsz _))⟩
  have hbr : ¬ RetBreach (p ++ [.extCall "getchar" [] 0]) m := by
    unfold RetBreach activeCalls
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ActiveCall.next]
    split
    · rename_i h; split at h
      · cases h; exact Mem.not_envMeets_zero _ _
      · cases h
    · exact id
  have hscan : ∀ v ops, (scan (stk [] (p ++ [.extCall "getchar" [] 0])) [.extRet v ops]).2 = false := by
    intro v ops; rw [stk_append]; rfl
  generalize hx : inp[Libc.doneCalls "getchar" (Event.eraseLog (m.histView (p ++ [.extCall "getchar" [] 0])))]? = x
  rcases x with _ | ch
  · obtain ⟨v, hv⟩ := hof Libc.eof
    refine ⟨some (.extRet _ _), (_, _), ⟨.extRet (r := some (.mk 32 Libc.eof)) (ops := []) ?_ .nil hv .here hbr, rfl⟩,
      by simp, by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨rfl, by rw [hx]⟩
  · obtain ⟨v, hv⟩ := hof (ch.zeroExtend 32)
    refine ⟨some (.extRet _ _), (_, _),
      ⟨.extRet (r := some (.mk 32 (ch.zeroExtend 32))) (ops := [.input 0 ch]) ?_ (.input .nil) hv .here hbr, rfl⟩,
      by simp, by simp [openLTS], trOK_snoc hg.1 (hscan _ _) (fun _ _ _ he => by cases he), trivial⟩
    rw [hE]; exact ⟨rfl, by rw [hx]⟩

/-- In a world that lists `putchar`, its contract is `putchar`'s, or the
one that admits reads of `stdout` (`putW_good`'s premise). -/
theorem envOf_putchar {W : World} {S : Linked} {syms : String → Nat} {A : Nat → Prop} (h : LibFn.putchar ∈ W.libc) :
    (envOf W S syms A).contract "putchar" = Libc.putchar ∨ ∃ so, (envOf W S syms A).contract "putchar" = Libc.putcharS so := by
  show ((LibFn.ofName? LibFn.putchar.name).bind _).getD _ = _ ∨ ∃ so, ((LibFn.ofName? LibFn.putchar.name).bind _).getD _ = _
  rw [LibFn.ofName?_name]
  simp only [Option.bind_some, LibFn.contract?, h, ↓reduceIte, Option.getD_some]
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

/-- In a world that lists `getchar`, its contract reads the world's
`stdin` (`getW_good`'s premise). -/
theorem envOf_getchar {W : World} {S : Linked} {syms : String → Nat} {A : Nat → Prop} (h : LibFn.getchar ∈ W.libc) :
    (envOf W S syms A).contract "getchar" = Libc.getcharFrom (W.stdin.getD []) := by
  show ((LibFn.ofName? LibFn.getchar.name).bind _).getD _ = _
  rw [LibFn.ofName?_name]
  simp only [Option.bind_some, LibFn.contract?, h, ↓reduceIte, Option.getD_some]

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
    · exact ⟨_, (_, _), ⟨hs, rfl⟩, trOK_plain hg.1 (hg.2.1 ev List.mem_cons_self),
        fun x hx => hg.2.1 x (List.mem_cons_of_mem _ hx), hg.2.2⟩
    · exact ⟨_, (_, _), ⟨hs, rfl⟩, by simpa using hg.1, hg.2.2⟩
  · have hne : ∀ evs t, s ≠ .emit evs t := fun evs t h => hem ⟨evs, t, h⟩
    rcases l with _ | ev
    · exact ⟨_, (_, _), ⟨hs, rfl⟩, by simpa using hg.1, emitOK_step hs hg.2⟩
    · by_cases hc : ∃ f abis sp, ev = .extCall f abis sp
      · obtain ⟨f, abis, sp, rfl⟩ := hc
        have hs0 := step_extCall_zero hnw hne hs
        exact ⟨_, (_, _), ⟨hs0, rfl⟩,
          trOK_snoc hg.1 (scan_single_notRet (fun _ _ h => by cases h) _) (fun _ _ _ h => by cases h; rfl),
          emitOK_step hs0 hg.2⟩
      · have hr : ∀ r ops, ev ≠ .extRet r ops := by
          rintro r ops rfl
          rcases step_extRet hs with ⟨stk, m, h⟩ | ⟨evs, t, h⟩
          · exact hnw _ _ h
          · exact hne _ _ h
        exact ⟨_, (_, _), ⟨hs, rfl⟩, trOK_plain hg.1 ⟨hr, fun f a sp h => hc ⟨f, a, sp, h⟩⟩, emitOK_step hs hg.2⟩

/-- **The program states of a derivation keep `Good`**, and a path
property `Z` that every step from a program state keeps (`hz`): a
waiting state is none of them, since from it the environment can break
its contract (`wait_envBad`), which only a state of `W` or `Q`
survives. -/
theorem good_node {L : Linked} {E : EnvSpec} {I W Q Z : State × List Event → Prop}
    (hQ : ∀ lg, ¬ Q (.envWrong, lg)) (hW : ∀ lg, ¬ W (.envWrong, lg))
    (hz : ∀ c l c', Z c → (∀ stk m, c.1 ≠ .wait stk m) → (openLTS L E).step c l c' → Z c')
    (c : State × List Event) (_ : I c)
    (hg : Good c ∧ Z c) (_ : ¬ (openLTS L E).final c) (hex : ∃ l c', (openLTS L E).step c l c')
    (hk : ∀ l c', (openLTS L E).step c l c' → Reach (openLTS L E) I W Q c') :
    ∃ l c', (openLTS L E).step c l c' ∧ Good c' ∧ Z c' := by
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
  · have hnw : ∀ stk m, c.1 ≠ .wait stk m := fun stk m h => hw ⟨stk, m, h⟩
    obtain ⟨l', c'', hs', hg'⟩ := good_step hg.1 hnw hs
    exact ⟨l', c'', hs', hg', hz c l' c'' hg.2 hnw hs'⟩

/-! ### The execution -/

variable {units : List Ast.Program} {W : World} {R : Plan W} (F : GBase units W R)
include F

omit F in
/-- **Each name the world needs is a symbol of the link with external
linkage**: `main`, by `MainFits`; `stdout`, by `LibFits`. -/
theorem names_mem {S : Linked} (hwf : WorldFits S W) : ∀ s ∈ W.names, (⟨none, s⟩ : Sym) ∈ S.syms := by
  intro s hs
  simp only [World.names, List.mem_append] at hs
  rcases hs with hs | hs
  · revert hs; revert hwf
    cases W.start
    intro hwf hs
    obtain ⟨-, -, -, -, -, -, hmain, -⟩ := hwf.2.2.2
    simp only [List.mem_singleton] at hs; subst hs; exact hmain
  · split at hs
    · rename_i hc
      simp only [List.mem_singleton] at hs; subst hs
      exact (hwf.1.2.2 hc).2.2.1
    · cases hs

omit F in
/-- **The world's names are at their grid addresses in `startMem`**
(`names_mem`, `startMem_ext`). -/
theorem symsAt_startMem {S : Linked} (hwf : WorldFits S W) :
    SymsAt S W (.wait [] (startMem S), []) (gridSyms S) := by
  intro m hm s hs
  simp only [State.wait.injEq] at hm
  obtain ⟨-, rfl⟩ := hm
  have he : ∃ b : Nat, S.syms[b]? = some ⟨none, s⟩ := List.getElem?_of_mem (names_mem hwf s hs)
  obtain ⟨blk, hblk, hadr, -⟩ := startMem_ext (Classical.choose_spec he) rfl
  exact ⟨_, blk, Classical.choose_spec he, hblk, by rw [hadr]; simp only [gridSyms, he, ↓reduceDIte]⟩

omit F in
theorem main_mem_names : "main" ∈ W.names := by
  unfold World.names; split; simp

omit F in
theorem returns_of {tr : List Event} (h : ∃ pre v sn, tr = pre ++ [.retOut v sn]) : Returns W tr := by
  unfold Returns; split; exact h

/-- **The execution of `realizable` from responses along a path**: from
`startMem`, with the world's names at their grid addresses and the
empty image area, `main`'s derivation (`reach_main`) has a path to its
return (`Reach.run`) that keeps `Good` and a path property `Z` of the
row's choosing, which `main`'s entry has (`hz₀`) and every step from a
program state keeps (`hz`), given a response at each of its waiting
states that has `Z` (`hr`). With `Z` true everywhere, `hr` is a
response at every waiting state; a row whose responses depend on
earlier choices (where `malloc` placed a block) records them in `Z`. -/
theorem GBase.exec_of_respond (os : List Compile.Opts) (ho : UnitOpts os units) (Z : State × List Event → Prop)
    (hz₀ : Z (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) []
      (startMem (linkOf units os)), [.callIn (gridSyms (linkOf units os) "main") [] [] 0 0]))
    (hr : ∀ c, F.Wt os (gridSyms (linkOf units os)) (fun _ => False) c → Good c → Z c →
      ∃ l c', (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step
          c l c' ∧ ¬ (c' = c ∧ l = none) ∧
        ¬ (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).envBad c' ∧
          Good c' ∧ Z c')
    (hz : ∀ c l c', Z c → (∀ stk m, c.1 ≠ .wait stk m) →
      (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step c l c' →
        Z c') :
    ExecOK (linkOf units os) W F.mainUnit F.mainDecl F.mainBody := by
  have hwf := F.wf os ho
  have hcl : StartupClass (linkOf units os) := (F.worldFits os ho).2.2.1
  have hm := startMem_init hwf hcl
  have hsy : SymsAt (linkOf units os) W (.wait [] (startMem (linkOf units os)), []) (gridSyms (linkOf units os)) :=
    symsAt_startMem (F.worldFits os ho)
  have hok := F.memOK_start os ho hm (cs := (startMem (linkOf units os)).constraints)
    (fun c hc => by rw [hm.constraints] at hc; cases hc) (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed
  have hnr : Libc.NoReads ([] : List EnvOp) := by simp [Libc.NoReads]
  have hpre := F.start os ho (gridSyms (linkOf units os)) (fun _ => False) hm hsy
    (fun _ => ⟨startMem_headroom hwf hcl, fun _ h => by cases h⟩)
    (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hok (.nil (A := fun _ => False)) hnr
  have hR := reach_main F ho (A := fun _ => False) (syms := gridSyms (linkOf units os))
    (f := gridSyms (linkOf units os) "main") (ops := []) (lo := 0) (top := 0)
    hpre (hok.envOps (.nil (A := fun _ => False)) hnr)
  have hg₀ : Good (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) []
      (startMem (linkOf units os)),
      [.callIn (gridSyms (linkOf units os) "main") [] [] 0 0]) := ⟨⟨by simp [OutFailed, scan], by simp⟩, trivial⟩
  obtain ⟨tr, q, hst, ⟨evs, v, m₂, k, a, rfl, -, ha, hd, hok₂, -⟩, hgq, -⟩ :=
    Reach.run (fun c => Good c ∧ Z c) (fun c hw _ hg => hr c hw hg.1 hg.2)
      (good_node (fun lg ⟨_, _, _, _, _, h, _⟩ => by cases h)
        (fun lg h => by
          obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ :=
            F.wt_callW os ho (gridSyms (linkOf units os)) (fun _ => False) _ h
          cases h) hz) hR ⟨hg₀, hz₀⟩
  have htr : evs = tr := by
    have := star_log hst
    simpa using this
  subst htr
  exact ⟨evs, v, m₂, k, a, hst, ha, hd, hok₂, hgq.1⟩

omit F in
/-- **The fact is not vacuous**: from `startMem`, with every name the
world needs at its grid address, the environment calls `main` in with no
operations, `GFacts.exec`'s execution reaches a return of `main`, and
`main` returns to the top level. -/
theorem realizable (F : GFacts units W R) (os : List Compile.Opts) (ho : UnitOpts os units) :
    Realizable (linkOf units os) W := by
  have hwf := F.wf os ho
  have hcl : StartupClass (linkOf units os) := (F.worldFits os ho).2.2.1
  have hm := startMem_init hwf hcl
  let syms := gridSyms (linkOf units os)
  have hsy : SymsAt (linkOf units os) W (.wait [] (startMem (linkOf units os)), []) syms :=
    symsAt_startMem (F.worldFits os ho)
  obtain ⟨b, blk, hb, hblk, hadr⟩ := hsy _ rfl "main" main_mem_names
  obtain ⟨blk', hblk', hga, hsh, -, hal⟩ := startMem_ext hb rfl
  rw [hblk] at hblk'; cases hblk'
  have hmain : (⟨none, "main"⟩ : Sym) ∈ (linkOf units os).syms := List.mem_of_getElem? hb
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
  obtain ⟨hret, hpar, -, hvar, hcov⟩ := main_sig F.toGBase ho
  have hrim : retInMem (linkOf units os).target ((linkOf units os).comps F.mainUnit) ((linkOf units os).enums F.mainUnit) F.mainDecl.type.ret.ty = false := by
    revert hret; cases F.mainDecl.type.ret.ty <;> simp [CType.nonAtomic, retInMem]
  let A : Nat → Prop := fun _ => False
  have hfa : syms "main" = gridAddr b := Option.some.inj (hadr.symm.trans hga)
  -- The call in.
  have hs₁ : Step (linkOf units os) (envOf W (linkOf units os) syms A) [] (.wait [] (startMem (linkOf units os)))
      (some (.callIn (syms "main") [] [] 0 0))
      (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) []
        (startMem (linkOf units os))) := by
    refine .callIn ?_ ⟨b, blk, "main", hblk, hal, hsh, hfa ▸ hadr, hku, F.mainDef os ho, hvar⟩ hcov .nil
      (.scalar hrim (by rw [hpar]; exact .nil)) F.vol (by rw [hpar]; exact .nil) (Mem.not_envMeets_zero _ _)
    simp only [ContractOK, Event.erase]
    rw [show Event.eraseLog ((startMem (linkOf units os)).histView []) = [] by
      simp only [Event.eraseLog, List.map_eq_nil_iff]; exact VerifiedCC.Proof.CStep.histViewOf_eq_nil.2 rfl]
    exact envOf_topLevel_callIn
  obtain ⟨evs, v, m₂, k, a, hst, ha, hd, hok₂, hgq⟩ := F.exec os ho
  have hty : a.fn.type.ret.ty.nonAtomic = .int .int := by rw [ha]; exact hret
  have hta : ToAbiRet (linkOf units os) ((linkOf units os).comps a.unit) ((linkOf units os).enums a.unit) m₂
      a.fn.type.ret.ty.nonAtomic (.int v) m₂ (some (.mk 32 (BitVec.ofInt 32 v))) := by
    rw [hty]; exact .val (.int (n := 4) rfl)
  have hxc : (m₂.freeAll k.scopes).ExposeClosure [.int v] (m₂.freeAll k.scopes) :=
    .done fun b blk' hr hb' => hok₂.envClosed b blk' (reachable_ints hr) hb'
  obtain ⟨sn, hsn⟩ := VerifiedCC.Proof.CStep.snapOK_exists hok₂.minv
  have hrs : (openLTS (linkOf units os) (envOf W (linkOf units os) syms A)).step
      (.ret (.int v) k a [] m₂, [.callIn (syms "main") [] [] 0 0] ++ evs)
      (some (.retOut (some (.mk 32 (BitVec.ofInt 32 v))) sn)) (.wait [] (m₂.freeAll k.scopes).recordRet,
        [.callIn (syms "main") [] [] 0 0] ++ evs ++ [.retOut (some (.mk 32 (BitVec.ofInt 32 v))) sn]) :=
    ⟨.retOut (fun _ _ _ _ _ h => nomatch h) hd hta hxc (.done hok₂.sharedResolved) hsn, rfl⟩
  refine ⟨A, (.wait [] (startMem (linkOf units os)), []), syms, _, _,
    ⟨hwf, rfl, _, hm, .inl ⟨F.startupOK os ho _, rfl⟩⟩, hsy, ?_,
    Star.step ⟨hs₁, rfl⟩ (hst.trans (Star.single hrs)), ⟨_, rfl⟩, returns_of ⟨[.callIn (syms "main") [] [] 0 0] ++ evs, some (.mk 32 (BitVec.ofInt 32 v)), sn, by simp⟩, ?_⟩
  · intro _ m hm'
    simp only [State.wait.injEq] at hm'
    obtain ⟨-, rfl⟩ := hm'
    exact startMem_headroom hwf hcl
  · have hp : Plain (.retOut (some (.mk 32 (BitVec.ofInt 32 v))) sn) := ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    exact (trOK_plain hgq hp).1

end TrackerTheorems.Top
