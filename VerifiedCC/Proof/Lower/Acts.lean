/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.Proof.Progress.Pres
import VerifiedCC.Proof.CStep.Jump

/-!
# The activations of a C state run definitions of the units

Every activation of a state of `C.openLTS L E` (the current one and the
suspended callers') runs a definition of the units (`ActIn`): an
internal call starts one with no result object (`C.Act.start u d body`
of `L.funDefIn u sym = some (d, body)`), a call in from the environment
(`callIn`, `callInVol`) one with the result object it provides, if any
(`C.Act.startIn u d body dest`), and binding objects changes only its
blocks (`C.Act.bind`). `ActsOK` is
preserved by every step (`ActsOK.step`); it is part of the invariants of
`Lower.correct` (`Inv`, `Rel.lean`), where it gives the activations'
objects the first slice's positive sizes.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The activation runs a definition of the units. -/
def ActIn (L : Linked) (a : Act) : Prop := ∃ sym, L.funDefIn a.unit sym = some (a.fn, a.body)

/-- The activation of a suspended frame. -/
def _root_.VerifiedCC.C.Frame.act : Frame → Act
  | .internal _ _ _ a | .pending _ _ _ _ _ _ _ a | .asm _ _ _ _ _ _ a => a

/-- Every activation of the state runs a definition of the units. -/
def ActsOK (L : Linked) : State → Prop
  | .stmt _ _ a stk _ | .expr _ _ _ a stk _ | .ret _ _ a stk _ => ActIn L a ∧ ∀ f ∈ stk, ActIn L f.act
  | .wait stk _ => ∀ f ∈ stk, ActIn L f.act
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => ActsOK L s

variable {L : Linked}

theorem ActIn.bind {a : Act} (h : ActIn L a) (x : String) (b : BlockId) : ActIn L (a.bind x b) := h

theorem ActIn.allocLocals {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) (ha : ActIn L a) :
    ActIn L a' := by
  induction h with
  | nil => exact ha
  | cons _ _ _ _ ih => exact ih (ha.bind _ _)

theorem ActIn.bindParams {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs)
    (ha : ActIn L a) : ActIn L a' := by
  induction h with
  | nil => exact ha
  | cons _ _ _ _ _ ih => exact ih (ha.bind _ _)
  | consFlt _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (ha.bind _ _)
  | consAgg _ _ _ _ _ _ _ _ ih => exact ih (ha.bind _ _)

theorem actIn_start {u sym d body} (h : L.funDefIn u sym = some (d, body)) : ActIn L (Act.start u d body) :=
  ⟨sym, h⟩

theorem frames_recordEv {stk : List Frame} (h : ∀ f ∈ stk, ActIn L f.act) (ev : Event) :
    ∀ f ∈ recordEv stk ev, ActIn L f.act := by
  match stk, h with
  | [], h => exact h
  | .internal e c k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.internal e c k a) List.mem_cons_self
    · exact frames_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev g hg
  | .pending f args hist rt e c k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.pending f args hist rt e c k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)
  | .asm info ins hist rs ds k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.asm info ins hist rs ds k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)

theorem frames_recordEvs {stk : List Frame} (h : ∀ f ∈ stk, ActIn L f.act) :
    ∀ evs : List Event, ∀ f ∈ evs.foldl recordEv stk, ActIn L f.act
  | [] => h
  | ev :: evs => frames_recordEvs (frames_recordEv h ev) evs

/-- **Every step keeps the activations' definitions.** -/
theorem ActsOK.step {E : EnvSpec} {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : ActsOK L s) : ActsOK L s' := by
  cases h with
  | block hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | call _ hc =>
    cases hc with
    | placeRefused | placeMemRefused => trivial
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      refine ⟨(actIn_start hdef).bindParams hb, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      have ha := (actIn_start hdef).bindParams hb
      refine ⟨ha, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | external | externalMem =>
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
  | retInternal => exact ⟨hs.2 _ (List.mem_cons_self ..), fun f hf => hs.2 f (List.mem_cons_of_mem _ hf)⟩
  | retOut => exact frames_recordEv hs.2 _
  | vol => exact ⟨hs.1, frames_recordEv hs.2 _⟩
  | volRMW => exact ⟨hs.1, frames_recordEvs hs.2 _⟩
  | atomicVol => exact ⟨hs.1, frames_recordEv hs.2 _⟩
  | initZeroVol | initVol => exact ⟨hs.1, frames_recordEv hs.2 _⟩
  | extRet => exact ⟨hs _ (List.mem_cons_self ..), fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | callIn _ ht _ _ _ _ _ hb | callInVol _ ht _ _ _ _ _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact ⟨(actIn_start hdef).bindParams hb, frames_recordEv hs _⟩
  | @envStep f₀ args hist rt e c k a stk m ops m₁ =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs (.pending f₀ args hist rt e c k a) List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  | gotoS _ _ _ hen => exact ⟨Proof.CStep.Enter.allocs (P := fun a _ => ActIn L a) (fun h ha => ha.allocLocals h) hen hs.1, hs.2⟩
  | switchV _ hen => exact ⟨Proof.CStep.Enter.allocs (P := fun a _ => ActIn L a) (fun h ha => ha.allocLocals h) hen hs.1, hs.2⟩
  | stmtExprS _ _ hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | gotoInS _ _ _ hen => exact ⟨Proof.CStep.Enter.allocs (P := fun a _ => ActIn L a) (fun h ha => ha.allocLocals h) hen hs.1, hs.2⟩
  | asmEnter | asmS0 =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs.1
    · exact frames_recordEv hs.2 _ f hf
  | asmRet => exact ⟨hs _ (List.mem_cons_self ..), frames_recordEv (fun f hf => hs f (List.mem_cons_of_mem _ hf)) _⟩
  | @asmStep info ins hist rs ds k a stk m ops m₁ =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs (.asm info ins hist rs ds k a) List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  | retOutMem | retOutMemMissing => exact frames_recordEv hs.2 _
  | _ => first | trivial | exact hs | (split <;> exact hs)

/-! ### The activations internal calls start

An activation directly above an internal caller's frame was started by
an internal call (`CallStep.internal`, `internalVol`, `internalVa`),
which starts it with `Act.start` and so with no result object
(`Act.resDest`), whatever its result type: the semantics gives an
internal call no ABI result object, even to a definition whose result
`retInMem` puts in memory (the slice's check, `Slice.checkFunction`, refuses such a
definition separately). A waiting stack has no internal frame on top (a
return to the environment, `Step.retOut`, `Step.retOutMem`, needs that;
an external call and an `asm` block push a frame of their own, and a
call in keeps the stack's shape, recording its event in the top frame
when there is one; a top-level call in starts from the empty stack). `IntRes` is preserved by every
step (`IntRes.step`), part of `Inv` (`Rel.lean`): a returning activation
with a result object returns to the environment. -/

/-- Each activation directly above an internal frame of `stk`, from `a`
on, has no result object. -/
def IntCallee : Act → List Frame → Prop
  | a, .internal _ _ _ a' :: stk => a.resDest = none ∧ IntCallee a' stk
  | _, .pending _ _ _ _ _ _ _ a' :: stk => IntCallee a' stk
  | _, .asm _ _ _ _ _ _ a' :: stk => IntCallee a' stk
  | _, [] => True

/-- A waiting stack: no internal frame on top, and `IntCallee` below. -/
def WaitInt : List Frame → Prop
  | .internal .. :: _ => False
  | .pending _ _ _ _ _ _ _ a :: stk => IntCallee a stk
  | .asm _ _ _ _ _ _ a :: stk => IntCallee a stk
  | [] => True

/-- `IntCallee` of a state's activation and stack, `WaitInt` of a
waiting stack. -/
def IntRes : State → Prop
  | .stmt _ _ a stk _ | .expr _ _ _ a stk _ | .ret _ _ a stk _ => IntCallee a stk
  | .wait stk _ => WaitInt stk
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => IntRes s

theorem intCallee_congr {a a' : Act} (h : a'.resDest = a.resDest) :
    ∀ {stk : List Frame}, IntCallee a stk → IntCallee a' stk
  | .internal .. :: _, hs => ⟨h.trans hs.1, hs.2⟩
  | .pending .. :: _, hs | .asm .. :: _, hs | [], hs => hs

theorem intCallee_recordEv (ev : Event) : ∀ {a : Act} {stk : List Frame}, IntCallee a stk → IntCallee a (recordEv stk ev)
  | _, .internal _ _ _ _ :: _, h => ⟨h.1, intCallee_recordEv ev h.2⟩
  | _, .pending .. :: _, h | _, .asm .. :: _, h | _, [], h => h

theorem intCallee_recordEvs : ∀ (evs : List Event) {a : Act} {stk : List Frame}, IntCallee a stk →
    IntCallee a (evs.foldl recordEv stk)
  | [], _, _, h => h
  | ev :: evs, _, _, h => intCallee_recordEvs evs (intCallee_recordEv ev h)

theorem waitInt_recordEv (ev : Event) : ∀ {stk : List Frame}, WaitInt stk → WaitInt (recordEv stk ev)
  | .pending .. :: _, h | .asm .. :: _, h | [], h => h

/-- A stack with no internal frame on top: `IntCallee` of any activation
above it is `WaitInt`. -/
theorem waitInt_of {a : Act} : ∀ {stk : List Frame}, (∀ e c k a' stk', stk ≠ .internal e c k a' :: stk') →
    IntCallee a stk → WaitInt stk
  | .internal .. :: _, hn, _ => (hn _ _ _ _ _ rfl).elim
  | .pending .. :: _, _, h | .asm .. :: _, _, h | [], _, h => h

theorem intCallee_of_wait {a : Act} : ∀ {stk : List Frame}, WaitInt stk → IntCallee a stk
  | .internal .. :: _, h => h.elim
  | .pending .. :: _, h | .asm .. :: _, h | [], h => h

/-- **Every step keeps `IntRes`.** -/
theorem IntRes.step {E : EnvSpec} {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : IntRes s) : IntRes s' := by
  cases h with
  | block hal => exact intCallee_congr (C.allocLocals_resDest hal) hs
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ _ _ _ _ _ _ hb
    | internalVa _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      exact ⟨(C.bindParams_resDest hb).trans rfl, hs⟩
    | external => exact hs
    | externalMem => simp only [IntRes] at hs ⊢; exact intCallee_congr (by rfl) hs
    | placeRefused | placeMemRefused => trivial
  | retInternal => exact hs.2
  | retOut hn | retOutMem hn | retOutMemMissing hn => exact waitInt_recordEv _ (waitInt_of hn hs)
  | vol | atomicVol | initZeroVol | initVol => exact intCallee_recordEv _ hs
  | volRMW => exact intCallee_recordEvs _ hs
  | extRet => simp only [IntRes, WaitInt] at hs ⊢; exact intCallee_congr (by rfl) hs
  | callIn _ _ _ _ _ _ _ hb | callInVol _ _ _ _ _ _ _ hb =>
    exact intCallee_recordEv _ (intCallee_congr (C.bindParams_resDest hb) (intCallee_of_wait hs))
  | envStep => exact hs
  | gotoS _ _ _ hen | switchV _ hen | gotoInS _ _ _ hen => exact intCallee_congr (C.enter_resDest hen) hs
  | stmtExprS _ _ hal => exact intCallee_congr (C.allocLocals_resDest hal) hs
  | asmEnter | asmS0 => exact intCallee_recordEv _ hs
  | asmRet => exact intCallee_recordEv _ hs
  | asmStep => exact hs
  | _ => first | trivial | exact hs | (refine intCallee_congr ?_ hs; rfl) | (split <;> exact hs)

end VerifiedCC.Proof.Lower
