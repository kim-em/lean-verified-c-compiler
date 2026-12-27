/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepTerm

/-!
# Internal calls' destinations are typed (`RetDstTyped`)

In every state the block semantics reaches, the destination of an
internal call has the callee's result type (`RetDstTyped`, which the
terminator simulation, `TermStep.termSim`, takes). This is a property of
the block semantics alone, from `ProgOk`: a call checks the callee's
signature against the call's (`CallStep.internal`), and `CallTyped` the
destination against the call's result type.

The invariant (`Typed`): the code still to run consists of instructions
of the units' functions (so every call in it is `CallTyped`); the
activation of each frame is of a function of the units; an internal
frame's destination has the result type of the activation directly above
it; and the environment has control only above a pending call or at the
top level, never directly above an internal frame.
-/

namespace VerifiedCC.Bridge.RetTyped

open C IR IR.Cfg Sem
open VerifiedCC.Bridge

variable {gs : List Cfg.Unit} {E : EnvSpec} {m₀ : Mem}

/-- Every call among `body` is typed. -/
def BodyOk (body : List Inst) : Prop := ∀ i ∈ body, CallTyped i

/-- The activation is of a function of the units. -/
def FnOk (gs : List Cfg.Unit) (a : Cfg.Act) : Prop := (a.unit, a.fn) ∈ funcsOf gs

/-- A destination has the result type of `fn`. -/
def DstOk (dst : Option ATemp) (fn : Func) : Prop := ∀ x, dst = some x → some x.1 = fn.sig.ret

/-- The frame directly below an activation of `fn`: if it is internal,
its destination has `fn`'s result type. -/
def Below (fn : Func) : List Cfg.Frame → Prop
  | .internal dst _ _ _ :: _ => DstOk dst fn
  | _ => True

/-- The rest of a frame's block. -/
def frameBody : Cfg.Frame → List Inst
  | .internal _ body _ _ => body
  | .pending _ _ _ _ _ body _ _ => body

/-- Every frame resumes typed code of a function of the units, above a
frame its result fits. -/
def Chain (gs : List Cfg.Unit) : List Cfg.Frame → Prop
  | [] => True
  | fr :: stk => BodyOk (frameBody fr) ∧ FnOk gs (frameAct fr) ∧ Below (frameAct fr).fn stk ∧ Chain gs stk

/-- The stack does not start with an internal frame. -/
def NotInt (stk : List Cfg.Frame) : Prop := ∀ dst body term a stk', stk ≠ .internal dst body term a :: stk'

/-- The invariant. -/
def Typed (gs : List Cfg.Unit) : Cfg.State → Prop
  | .run body _ a stk _ => BodyOk body ∧ FnOk gs a ∧ Below a.fn stk ∧ Chain gs stk
  | .wait stk _ => Chain gs stk ∧ NotInt stk
  | _ => True

theorem below_recordEv {fn : Func} {stk : List Cfg.Frame} (ev : Event) (h : Below fn stk) :
    Below fn (recordEv stk ev) := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h => exact h
  | .pending .. :: _, _ => trivial

theorem chain_recordEv {stk : List Cfg.Frame} (ev : Event) (h : Chain gs stk) : Chain gs (recordEv stk ev) := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h => exact ⟨h.1, h.2.1, below_recordEv ev h.2.2.1, chain_recordEv ev h.2.2.2⟩
  | .pending .. :: _, h => exact h

theorem notInt_recordEv {stk : List Cfg.Frame} (ev : Event) (h : NotInt stk) : NotInt (recordEv stk ev) := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h => exact absurd rfl (h _ _ _ _ _)
  | .pending .. :: _, _ => intro _ _ _ _ _ h; cases h

theorem below_notInt {fn : Func} {stk : List Cfg.Frame} (h : NotInt stk) : Below fn stk := by
  match stk, h with
  | [], _ => trivial
  | .internal .. :: _, h => exact absurd rfl (h _ _ _ _ _)
  | .pending .. :: _, _ => trivial

theorem funcIn_mem {u : Nat} {sym : String} {fn : Func} (h : funcIn gs u sym = some fn) : (u, fn) ∈ funcsOf gs := by
  unfold funcIn at h
  split at h
  · rename_i g hg
    unfold funcsOf
    refine List.mem_flatMap.2 ⟨(g, u), List.mem_zipIdx_iff_getElem?.2 hg, ?_⟩
    exact List.mem_map.2 ⟨fn, List.mem_of_find?_eq_some h, rfl⟩
  · cases h

theorem lookup_mem {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β}, xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by cases h
  | (l', b') :: xs, l, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; rw [show l = l' from (beq_iff_eq.1 he)]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem block_ok (hok : ProgOk gs) {a : Cfg.Act} (hf : FnOk gs a) {l : Label} {blk : Cfg.Block}
    (h : a.fn.block l = some blk) : BodyOk blk.body :=
  fun i hi => hok.calls _ _ hf l blk (lookup_mem h) i hi

theorem fn_ok (hok : ProgOk gs) {u : Nat} {fn : Func} (hf : (u, fn) ∈ funcsOf gs) {l : Label} {blk : Cfg.Block}
    (h : fn.block l = some blk) : BodyOk blk.body :=
  fun i hi => hok.calls _ _ hf l blk (lookup_mem h) i hi

theorem typed_step (hok : ProgOk gs) {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Step instrSem gs E log s l s') (h : Typed gs s) : Typed gs s' := by
  cases hs with
  | op _ _ _ =>
    obtain ⟨hb, hf, hbl, hc⟩ := h
    exact ⟨fun i hi => hb i (List.mem_cons_of_mem _ hi), hf, hbl, hc⟩
  | opUB => trivial
  | vaArgPlacedUB => trivial
  | vol _ _ _ | atomVol _ _ _ =>
    obtain ⟨hb, hf, hbl, hc⟩ := h
    exact ⟨fun i hi => hb i (List.mem_cons_of_mem _ hi), hf, below_recordEv _ hbl, chain_recordEv _ hc⟩
  | volUB => trivial
  | call hc =>
    obtain ⟨hb, hf, hbl, hch⟩ := h
    have hct := hb _ List.mem_cons_self
    have hbody : BodyOk _ := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    cases hc with
    | internal _ _ _ _ _ _ hfn hsig _ _ _ heb =>
      have hm := funcIn_mem hfn
      refine ⟨fn_ok hok hm heb, hm, ?_, hbody, hf, hbl, hch⟩
      intro x hx
      show some x.1 = _ ; simp only [Cfg.Act.start]; rw [hsig.ret]; exact hct.2 x hx
    | placeRefused => trivial
    | _ =>
      exact ⟨⟨hbody, hf, hbl, hch⟩, fun _ _ _ _ _ h => by cases h⟩
  | callUB => trivial
  | callMem hc =>
    obtain ⟨hb, hf, hbl, hch⟩ := h
    have hbody : BodyOk _ := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    cases hc with
    | internal _ _ _ _ _ _ hfn _ _ _ _ _ _ heb =>
      have hm := funcIn_mem hfn
      refine ⟨fn_ok hok hm heb, hm, ?_, hbody, hf, hbl, hch⟩
      intro x hx; cases hx
    | placeRefused | placeMemRefused => trivial
    | external =>
      exact ⟨⟨hbody, hf, hbl, hch⟩, fun _ _ _ _ _ h => by cases h⟩
  | callMemUB => trivial
  | endFull =>
    obtain ⟨hb, hf, hbl, hc⟩ := h
    exact ⟨fun i hi => hb i (List.mem_cons_of_mem _ hi), hf, hbl, hc⟩
  | alloc _ =>
    obtain ⟨hb, hf, hbl, hc⟩ := h
    exact ⟨fun i hi => hb i (List.mem_cons_of_mem _ hi), hf, hbl, hc⟩
  | allocUB => trivial
  | free =>
    obtain ⟨hb, hf, hbl, hc⟩ := h
    exact ⟨fun i hi => hb i (List.mem_cons_of_mem _ hi), hf, hbl, hc⟩
  | dynAlloc | alloca =>
    obtain ⟨hb, hf, hbl, hc⟩ := h
    exact ⟨fun i hi => hb i (List.mem_cons_of_mem _ hi), hf, hbl, hc⟩
  | dynAllocUB | allocaUB => trivial
  | jump ht =>
    obtain ⟨-, hf, hbl, hc⟩ := h
    obtain ⟨hblk, vs, -, -, rfl⟩ := ht
    exact ⟨block_ok hok hf hblk, hf, hbl, hc⟩
  | branch _ _ ht =>
    obtain ⟨-, hf, hbl, hc⟩ := h
    obtain ⟨hblk, vs, -, -, rfl⟩ := ht
    exact ⟨block_ok hok hf hblk, hf, hbl, hc⟩
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | @retInternal r first a dst body term a' stk m v _ _ =>
    obtain ⟨-, -, -, hb, hf, hbl, hc⟩ := h
    cases dst <;> exact ⟨hb, hf, hbl, hc⟩
  | retIndetUB => trivial
  | retOut hni _ _ _ =>
    obtain ⟨-, -, -, hc⟩ := h
    exact ⟨chain_recordEv _ hc, notInt_recordEv _ hni⟩
  | retOutUB => trivial
  | retOutRefused => trivial
  | retUB => trivial
  | trap => trivial
  | @extRet f args hist rt dst body term a stk m r ops m₁ m₂ v _ _ =>
    obtain ⟨⟨hb, hf, hbl, hc⟩, -⟩ := h
    cases dst <;> exact ⟨hb, hf, hbl, hc⟩
  | callIn _ ht _ _ _ heb =>
    obtain ⟨hc, hni⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, hfn, -⟩ := ht
    have hm := funcIn_mem hfn
    exact ⟨fn_ok hok hm heb, hm, below_notInt (notInt_recordEv _ hni), chain_recordEv _ hc⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact h
  | envStep _ => exact ⟨h.1, fun _ _ _ _ _ e => by cases e⟩
  | envBad _ => trivial

theorem typed_star (hok : ProgOk gs) {c c' : Cfg.State × List Event} {tr : List Event}
    (hs : Star (Cfg.lts gs E) c tr c') (h : Typed gs c.1) : Typed gs c'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (typed_step hok h₁.1 h)

/-- **Internal calls' destinations are typed** in every reachable state,
from `ProgOk`. -/
theorem retDstTyped (hok : ProgOk gs) : TermStep.RetDstTyped gs E m₀ := by
  intro tr r a dst body term a' stk m log hs x hx
  have h := typed_star hok hs (show Typed gs (.wait [] m₀) from ⟨trivial, fun _ _ _ _ _ h => by cases h⟩)
  exact h.2.2.1 x hx

end VerifiedCC.Bridge.RetTyped
