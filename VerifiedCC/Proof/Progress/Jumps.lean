/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Pres

/-!
# `break` and `continue` find their loop

`JInv`: every `break` and `continue` a state may still execute is inside a
loop of its continuation (`Typed1.jumps`, with `Cont.inLoop` for the
context), in the current activation and in the suspended ones. Every
step keeps it (`JInv.step`, given `SInv`, which rules out the statements
outside the first slice), so every reachable state satisfies it
(`SJInv.star`), and in such a state `break` and `continue` step
(`inLoop_breakOut`, `inLoop_continueAt`).

Owner: lane B.
-/

namespace VerifiedCC.Proof.Progress

open CFrontend CFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec}

/-- A continuation is inside a loop of the activation. -/
def _root_.VerifiedCC.C.Cont.inLoop : Cont → Bool
  | .stop => false
  | .seq _ k | .initRest _ _ _ k | .endBlock _ k | .endSwitch k => k.inLoop
  | .loopWhile .. | .loopDo .. | .loopFor .. => true

/-- The statements a continuation will run have their jumps inside loops. -/
def JK : Cont → Prop
  | .stop => True
  | .seq rest k => (∀ s ∈ rest, Typed1.jumps k.inLoop s = true) ∧ JK k
  | .initRest _ _ _ k | .endBlock _ k | .endSwitch k => JK k
  | .loopWhile _ body k | .loopDo body _ k | .loopFor _ _ body k => Typed1.jumps true body = true ∧ JK k

/-- The statements an expression context will run have their jumps
inside loops. -/
def JC (lp : Bool) : ExprCont → Prop
  | .ite t e => Typed1.jumps lp t = true ∧ Typed1.jumps lp e = true
  | .whileCond _ b | .doCond b _ | .forCond _ _ b | .forStep _ _ b => Typed1.jumps true b = true
  | _ => True

/-- A suspended activation's jumps are inside loops. -/
def JF : Frame → Prop
  | .internal _ c k _ | .pending _ _ _ _ _ c k _ => JC k.inLoop c ∧ JK k

/-- **The jump invariant.** -/
def JInv : State → Prop
  | .stmt s k _ stk _ => Typed1.jumps k.inLoop s = true ∧ JK k ∧ ∀ f ∈ stk, JF f
  | .expr _ c k _ stk _ => JC k.inLoop c ∧ JK k ∧ ∀ f ∈ stk, JF f
  | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, JF f
  | .wrong | .envWrong | .halted => True

theorem jumps_null {lp : Bool} : Typed1.jumps lp .null = true := by simp [Typed1.jumps]

theorem jumpsList_mem {lp : Bool} : ∀ {ss : List Stmt}, Typed1.jumpsList lp ss = true →
    ∀ s ∈ ss, Typed1.jumps lp s = true
  | [], _, _, h => by cases h
  | s :: ss, h, t, ht => by
    simp only [Typed1.jumpsList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact jumpsList_mem h.2 t ht

theorem jumpsArr_mem {lp : Bool} {xs : Array Stmt} (h : Typed1.jumpsArr lp xs = true) :
    ∀ s ∈ xs.toList, Typed1.jumps lp s = true := by
  cases xs
  simp only [Typed1.jumpsArr] at h
  exact jumpsList_mem h

theorem JK.breakOut : ∀ {k k' : Cont} {bs : List BlockId}, JK k → k.breakOut = some (bs, k') → JK k'
  | .stop, _, _, _, h => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, hk, h => JK.breakOut (k := k) hk.2 h
  | .initRest _ _ _ k, _, _, hk, h => JK.breakOut (k := k) hk h
  | .endBlock _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, h', -, rfl⟩ := h
    exact JK.breakOut (k := k) hk h'
  | .loopWhile .., _, _, hk, h | .loopDo .., _, _, hk, h | .loopFor .., _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hk.2
  | .endSwitch _, _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hk

theorem JK.continueAt : ∀ {k k' : Cont} {bs : List BlockId}, JK k → k.continueAt = some (bs, k') → JK k'
  | .stop, _, _, _, h => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, hk, h => JK.continueAt (k := k) hk.2 h
  | .initRest _ _ _ k, _, _, hk, h => JK.continueAt (k := k) hk h
  | .endSwitch k, _, _, hk, h => JK.continueAt (k := k) hk h
  | .endBlock _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, h', -, rfl⟩ := h
    exact JK.continueAt (k := k) hk h'
  | .loopWhile .., _, _, hk, h | .loopDo .., _, _, hk, h | .loopFor .., _, _, hk, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hk

/-- Inside a loop, `break` finds it. -/
theorem inLoop_breakOut : ∀ {k : Cont}, k.inLoop = true → ∃ bs k', k.breakOut = some (bs, k')
  | .stop, h => by cases h
  | .seq _ k, h | .initRest _ _ _ k, h => inLoop_breakOut (k := k) h
  | .endBlock _ k, h => by
    obtain ⟨bs, k', h'⟩ := inLoop_breakOut (k := k) h
    exact ⟨_, k', by simp only [Cont.breakOut, h', Option.map_some]; rfl⟩
  | .loopWhile .., _ | .loopDo .., _ | .loopFor .., _ | .endSwitch _, _ => ⟨_, _, rfl⟩

/-- Inside a loop, `continue` finds it. -/
theorem inLoop_continueAt : ∀ {k : Cont}, k.inLoop = true → ∃ bs k', k.continueAt = some (bs, k')
  | .stop, h => by cases h
  | .seq _ k, h | .initRest _ _ _ k, h | .endSwitch k, h => inLoop_continueAt (k := k) h
  | .endBlock _ k, h => by
    obtain ⟨bs, k', h'⟩ := inLoop_continueAt (k := k) h
    exact ⟨_, k', by simp only [Cont.continueAt, h', Option.map_some]; rfl⟩
  | .loopWhile .., _ | .loopDo .., _ | .loopFor .., _ => ⟨_, _, rfl⟩

theorem JF.recordEv {stk : List Frame} (h : ∀ f ∈ stk, JF f) (ev : Event) : ∀ f ∈ C.recordEv stk ev, JF f := by
  match stk, h with
  | .pending .. :: stk, h =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h f (List.mem_cons_of_mem _ hf)
  | [], h => exact h
  | .internal .. :: _, h => exact h

/-- A function of the units has its jumps inside loops. -/
theorem fun_jumps (hU : Units L) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) : Typed1.jumps false body.body = true := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  exact func_jumps (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func

/-- **Preservation** of the jump invariant. -/
theorem JInv.step (hU : Units L) {log : List Event} {s s' : State} {l : Option Event} (h : Step L E log s l s')
    (hs : SInv L s) (hj : JInv s) : JInv s' := by
  cases h with
  | nullSeq => exact ⟨hj.2.1.1 _ (List.mem_cons_self ..), ⟨fun s hs => hj.2.1.1 s (List.mem_cons_of_mem _ hs),
      hj.2.1.2⟩, hj.2.2⟩
  | nullSeqEnd => exact ⟨jumps_null, hj.2.1.2, hj.2.2⟩
  | nullEnd => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | nullWhile => exact ⟨hj.2.1.1, hj.2.1.2, hj.2.2⟩
  | nullDo => exact ⟨hj.2.1.1, hj.2.1.2, hj.2.2⟩
  | nullForStep => exact ⟨hj.2.1.1, hj.2.1.2, hj.2.2⟩
  | nullFor => exact ⟨hj.2.1.1, hj.2.1.2, hj.2.2⟩
  | nullStop => exact hj.2.2
  | exprS => exact ⟨trivial, hj.2⟩
  | block => exact ⟨jumps_null, ⟨jumpsArr_mem (by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1), hj.2.1⟩, hj.2.2⟩
  | blockUB => trivial
  | initS | initAgg => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initNil => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initStore => exact ⟨trivial, hj.2.1, hj.2.2⟩
  | initZero => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | iteS => exact ⟨by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1, hj.2⟩
  | whileS | forS => exact ⟨by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1, hj.2⟩
  | doS | forNone =>
    exact ⟨by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1, ⟨by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1, hj.2.1⟩, hj.2.2⟩
  | breakS hb => exact ⟨jumps_null, hj.2.1.breakOut hb, hj.2.2⟩
  | continueS hb => exact ⟨jumps_null, hj.2.1.continueAt hb, hj.2.2⟩
  | retNone => exact hj.2.2
  | retSome => exact ⟨trivial, hj.2⟩
  | switchS | labelS | caseS | defaultS | gotoLeave | gotoS =>
    obtain ⟨-, -, _, _, -, hg, -⟩ := hs; exact absurd hg.1 (by simp [Typed1.stmt])
  | gotoUB => trivial
  | nullSwitch => obtain ⟨-, -, -, -, -, -, ⟨⟩⟩ := hs
  | switchV | switchSkip => obtain ⟨-, -, -, -, -, -, -, -, ⟨⟩, -⟩ := hs
  | switchEnterUB | switchUB => trivial
  | exprStep => exact hj
  | exprUB | exprUBSome | exprConflictUB | callUB => trivial
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef =>
      exact ⟨by simpa [Cont.inLoop] using fun_jumps hU hdef, trivial, fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨hj.1, hj.2.1⟩
        · exact hj.2.2 f hf⟩
    | external =>
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨hj.1, hj.2.1⟩
      · exact hj.2.2 f hf
  | discardV | discardL => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | iteV =>
    rename_i b _
    cases b
    · exact ⟨hj.1.2, hj.2.1, hj.2.2⟩
    · exact ⟨hj.1.1, hj.2.1, hj.2.2⟩
  | whileV | forV =>
    split
    · exact ⟨hj.1, ⟨hj.1, hj.2.1⟩, hj.2.2⟩
    · exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | doV =>
    split
    · exact ⟨by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1, hj.2.1, hj.2.2⟩
    · exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | forStepV => exact ⟨by simpa [Typed1.jumps, JC, Cont.inLoop] using hj.1, hj.2.1, hj.2.2⟩
  | condUB => trivial
  | retV => exact hj.2.2
  | retMissingUB => trivial
  | initV => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initUB => trivial
  | retInternal =>
    have hf := hj _ (List.mem_cons_self ..)
    exact ⟨hf.1, hf.2, fun f h => hj f (List.mem_cons_of_mem _ h)⟩
  | retIndetUB => trivial
  | retOut => exact JF.recordEv hj _
  | retOutUB => trivial
  | extRet =>
    have hf := hj _ (List.mem_cons_self ..)
    exact ⟨hf.1, hf.2, fun f h => hj f (List.mem_cons_of_mem _ h)⟩
  | callIn _ ht =>
    obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht
    exact ⟨by simpa [Cont.inLoop] using fun_jumps hU hdef, trivial, JF.recordEv hj _⟩
  | callInUB => trivial
  | exit | abort => trivial
  | envIdle => exact hj
  | envStep =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have := hj _ (List.mem_cons_self ..); exact this
    · exact hj f (List.mem_cons_of_mem _ hf)
  | envBad => trivial

/-- Every state reachable from one satisfying both invariants satisfies
them. -/
theorem SJInv.star (hU : Units L) {s s' : State × List Event} {tr : List Event} (h : Star (openLTS L E) s tr s')
    (hs : SInv L s.1 ∧ JInv s.1) : SInv L s'.1 ∧ JInv s'.1 := by
  induction h with
  | refl => exact hs
  | step h₁ _ ih => exact ih ⟨SInv.step hU h₁.1 hs.1, JInv.step hU h₁.1 hs.1 hs.2⟩

/-- A startup memory satisfies both invariants. -/
theorem sjInv_init {m₀ : Mem} (h : InitMem L m₀) : SInv L (.wait [] m₀) ∧ JInv (.wait [] m₀) :=
  ⟨sInv_init h, fun _ h => by cases h⟩

end VerifiedCC.Proof.Progress
