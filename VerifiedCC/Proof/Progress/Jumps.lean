/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Pres

/-!
# `break` and `continue` find their loop

`JInv`: every `break` a state may still execute is inside a loop or
`switch` of its continuation, and every `continue` inside a loop
(`Typed.jumps`, with `Cont.inBrk` and `Cont.inLoop` for the context), in
the current activation and in the suspended ones. Every
step keeps it (`JInv.step`, given `SInv`, which rules out the statements
outside the slice), so every reachable state satisfies it
(`SJInvAt.star`), and in such a state `break` and `continue` step
(`inBrk_breakOut`, `inLoop_continueAt`). A `switch` jumps to a `case`
or `default` label along a path of its body (`seek`) whose frames keep
the invariant (`JPath`, `seek_jpath`, `enter_jk`).

Owner: lane B.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

/-- A continuation is inside a loop or `switch` of the activation:
`break` has a target. -/
def _root_.VerifiedCC.C.Cont.inBrk : Cont → Bool
  | .stop => false
  | .seq _ k | .initRest _ _ _ k | .initSlots _ _ _ k | .endBlock _ k => k.inBrk
  | .loopWhile .. | .loopDo .. | .loopFor .. | .endSwitch _ => true
  | .stmtExpr _ _ _ _ _ k => k.inBrk

/-- A continuation is inside a loop of the activation. -/
def _root_.VerifiedCC.C.Cont.inLoop : Cont → Bool
  | .stop => false
  | .seq _ k | .initRest _ _ _ k | .initSlots _ _ _ k | .endBlock _ k | .endSwitch k => k.inLoop
  | .loopWhile .. | .loopDo .. | .loopFor .. => true
  | .stmtExpr _ _ _ _ _ k => k.inLoop

/-- The statements an expression context will run have their jumps
inside loops and `switch`es. -/
def JC (brk lp : Bool) : ExprCont → Prop
  | .ite t e => Typed.jumps brk lp t = true ∧ Typed.jumps brk lp e = true
  | .whileCond _ b | .doCond b _ | .forCond _ _ b _ | .forStep _ _ b _ => Typed.jumps true true b = true
  | .switchCond b => Typed.jumps true lp b = true
  | .tmps _ c => JC brk lp c
  | _ => True

/-- The statements a continuation will run have their jumps inside loops
and `switch`es. -/
def JK : Cont → Prop
  | .stop => True
  | .seq rest k => (∀ s ∈ rest, Typed.jumps k.inBrk k.inLoop s = true) ∧ JK k
  | .initRest _ _ _ k | .initSlots _ _ _ k | .endBlock _ k | .endSwitch k => JK k
  | .loopWhile _ body k | .loopDo body _ k | .loopFor _ _ body _ k => Typed.jumps true true body = true ∧ JK k
  | .stmtExpr _ _ _ _ c k => JC k.inBrk k.inLoop c ∧ JK k

/-- A suspended activation's jumps are inside loops and `switch`es. -/
def JF : Frame → Prop
  | .internal _ c k _ | .pending _ _ _ _ _ c k _ => JC k.inBrk k.inLoop c ∧ JK k
  | .asm .. => False

/-- **The jump invariant.** -/
def JInv : State → Prop
  | .stmt s k _ stk _ => Typed.jumps k.inBrk k.inLoop s = true ∧ JK k ∧ ∀ f ∈ stk, JF f
  | .expr _ c k _ stk _ => JC k.inBrk k.inLoop c ∧ JK k ∧ ∀ f ∈ stk, JF f
  | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, JF f
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => JInv s

/-- Adding a temporary keeps the jumps of an expression context. -/
theorem JC_addTmp {brk lp : Bool} (b : BlockId) (c : ExprCont) : JC brk lp (c.addTmp b) ↔ JC brk lp c := by
  cases c <;> simp [ExprCont.addTmp, JC]

/-- Adding a block to the base of a continuation changes no loop,
`switch` or statement it holds. -/
theorem jumps_addBase (b : BlockId) : ∀ k : Cont,
    (k.addBase b).inBrk = k.inBrk ∧ (k.addBase b).inLoop = k.inLoop ∧ (JK (k.addBase b) ↔ JK k)
  | .stop => by simp [Cont.addBase]
  | .endBlock bs k => by
    by_cases hk : k = .stop
    · subst hk; simp [Cont.addBase, Cont.inBrk, Cont.inLoop, JK]
    · have ih := jumps_addBase b k
      rw [addBase_endBlock hk]
      simp only [Cont.inBrk, Cont.inLoop, JK]
      exact ih
  | .seq rest k => by
    have ih := jumps_addBase b k
    simp only [Cont.addBase, Cont.inBrk, Cont.inLoop, JK, ih.1, ih.2.1, ih.2.2, and_self]
  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k => by
    have ih := jumps_addBase b k
    simp only [Cont.addBase, Cont.inBrk, Cont.inLoop, JK, ih.2.2, and_self]
  | .initRest _ _ _ k | .initSlots _ _ _ k | .endSwitch k => by
    have ih := jumps_addBase b k
    simp only [Cont.addBase, Cont.inBrk, Cont.inLoop, JK, ih.1, ih.2.1, ih.2.2, and_self]
  | .stmtExpr _ _ _ _ _ k => by
    have ih := jumps_addBase b k
    simp only [Cont.addBase, Cont.inBrk, Cont.inLoop, JK, ih.1, ih.2.1, ih.2.2, and_self]

/-- So does dropping blocks from it. -/
theorem jumps_dropBase (bs : List BlockId) : ∀ k : Cont,
    (k.dropBase bs).inBrk = k.inBrk ∧ (k.dropBase bs).inLoop = k.inLoop ∧ (JK (k.dropBase bs) ↔ JK k)
  | .stop => by simp [Cont.dropBase]
  | .endBlock bs' k => by
    by_cases hk : k = .stop
    · subst hk; simp [Cont.dropBase, Cont.inBrk, Cont.inLoop, JK]
    · have ih := jumps_dropBase bs k
      rw [dropBase_endBlock hk]
      simp only [Cont.inBrk, Cont.inLoop, JK]
      exact ih
  | .seq rest k => by
    have ih := jumps_dropBase bs k
    simp only [Cont.dropBase, Cont.inBrk, Cont.inLoop, JK, ih.1, ih.2.1, ih.2.2, and_self]
  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k => by
    have ih := jumps_dropBase bs k
    simp only [Cont.dropBase, Cont.inBrk, Cont.inLoop, JK, ih.2.2, and_self]
  | .initRest _ _ _ k | .initSlots _ _ _ k | .endSwitch k => by
    have ih := jumps_dropBase bs k
    simp only [Cont.dropBase, Cont.inBrk, Cont.inLoop, JK, ih.1, ih.2.1, ih.2.2, and_self]
  | .stmtExpr _ _ _ _ _ k => by
    have ih := jumps_dropBase bs k
    simp only [Cont.dropBase, Cont.inBrk, Cont.inLoop, JK, ih.1, ih.2.1, ih.2.2, and_self]

/-- The jumps of a suspended frame given a fresh temporary. -/
theorem JF_addTmp {c : ExprCont} {k : Cont} (b : BlockId) (h : JC k.inBrk k.inLoop c ∧ JK k) :
    JC (k.addBase b).inBrk (k.addBase b).inLoop (c.addTmp b) ∧ JK (k.addBase b) := by
  rw [(jumps_addBase b k).1, (jumps_addBase b k).2.1]
  exact ⟨(JC_addTmp b c).2 h.1, (jumps_addBase b k).2.2.2 h.2⟩

theorem jumps_null {brk lp : Bool} : Typed.jumps brk lp .null = true := by simp [Typed.jumps]

theorem jumpsList_mem {brk lp : Bool} : ∀ {ss : List Stmt}, Typed.jumpsList brk lp ss = true →
    ∀ s ∈ ss, Typed.jumps brk lp s = true
  | [], _, _, h => by cases h
  | s :: ss, h, t, ht => by
    simp only [Typed.jumpsList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact jumpsList_mem h.2 t ht

theorem jumpsArr_mem {brk lp : Bool} {xs : Array Stmt} (h : Typed.jumpsArr brk lp xs = true) :
    ∀ s ∈ xs.toList, Typed.jumps brk lp s = true := by
  cases xs
  simp only [Typed.jumpsArr] at h
  exact jumpsList_mem h

theorem JK.breakOut : ∀ {k k' : Cont} {bs : List BlockId}, JK k → k.breakOut = some (bs, k') → JK k'
  | .stop, _, _, _, h => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, hk, h => JK.breakOut (k := k) hk.2 h
  | .initRest _ _ _ k, _, _, hk, h | .initSlots _ _ _ k, _, _, hk, h => JK.breakOut (k := k) hk h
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
  | .stmtExpr _ _ _ _ _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, h', -, rfl⟩ := h
    exact JK.breakOut (k := k) hk.2 h'

theorem JK.continueAt : ∀ {k k' : Cont} {bs : List BlockId}, JK k → k.continueAt = some (bs, k') → JK k'
  | .stop, _, _, _, h => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, hk, h => JK.continueAt (k := k) hk.2 h
  | .initRest _ _ _ k, _, _, hk, h | .initSlots _ _ _ k, _, _, hk, h => JK.continueAt (k := k) hk h
  | .endSwitch k, _, _, hk, h => JK.continueAt (k := k) hk h
  | .endBlock _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, h', -, rfl⟩ := h
    exact JK.continueAt (k := k) hk h'
  | .loopWhile .., _, _, hk, h | .loopDo .., _, _, hk, h | .loopFor .., _, _, hk, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hk
  | .stmtExpr _ _ _ _ _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, h', -, rfl⟩ := h
    exact JK.continueAt (k := k) hk.2 h'

/-- Inside a loop or `switch`, `break` finds it. -/
theorem inBrk_breakOut : ∀ {k : Cont}, k.inBrk = true → ∃ bs k', k.breakOut = some (bs, k')
  | .stop, h => by cases h
  | .seq _ k, h | .initRest _ _ _ k, h | .initSlots _ _ _ k, h => inBrk_breakOut (k := k) h
  | .endBlock _ k, h => by
    obtain ⟨bs, k', h'⟩ := inBrk_breakOut (k := k) h
    exact ⟨_, k', by simp only [Cont.breakOut, h', Option.map_some]; rfl⟩
  | .loopWhile .., _ | .loopDo .., _ | .loopFor .., _ | .endSwitch _, _ => ⟨_, _, rfl⟩
  | .stmtExpr _ _ _ _ _ k, h => by
    obtain ⟨bs, k', h'⟩ := inBrk_breakOut (k := k) h
    exact ⟨_, k', by simp only [Cont.breakOut, h', Option.map_some]; rfl⟩

/-- Inside a loop, `continue` finds it. -/
theorem inLoop_continueAt : ∀ {k : Cont}, k.inLoop = true → ∃ bs k', k.continueAt = some (bs, k')
  | .stop, h => by cases h
  | .seq _ k, h | .initRest _ _ _ k, h | .initSlots _ _ _ k, h | .endSwitch k, h => inLoop_continueAt (k := k) h
  | .endBlock _ k, h => by
    obtain ⟨bs, k', h'⟩ := inLoop_continueAt (k := k) h
    exact ⟨_, k', by simp only [Cont.continueAt, h', Option.map_some]; rfl⟩
  | .loopWhile .., _ | .loopDo .., _ | .loopFor .., _ => ⟨_, _, rfl⟩
  | .stmtExpr _ _ _ _ _ k, h => by
    obtain ⟨bs, k', h'⟩ := inLoop_continueAt (k := k) h
    exact ⟨_, k', by simp only [Cont.continueAt, h', Option.map_some]; rfl⟩

/-! ### Jumps into a `switch` body -/

/-- The frames of a path into a statement whose `break`s and `continue`s
have targets in the context `brk`, `lp`, and its target. -/
def JPath : Bool → Bool → List PathFrame → Stmt → Prop
  | brk, lp, [], t => Typed.jumps brk lp t = true
  | brk, lp, .seq rest :: fs, t => (∀ s ∈ rest, Typed.jumps brk lp s = true) ∧ JPath brk lp fs t
  | brk, lp, .block _ :: fs, t => JPath brk lp fs t
  | _, _, .loopWhile _ b :: fs, t | _, _, .loopDo b _ :: fs, t | _, _, .loopFor _ _ b _ :: fs, t =>
      Typed.jumps true true b = true ∧ JPath true true fs t
  | _, lp, .endSwitch :: fs, t => JPath true lp fs t

mutual
theorem seek_jpath : ∀ {J : JumpTo} {brk lp : Bool} (s : Stmt) {fs : List PathFrame} {t : Stmt},
    Typed.jumps brk lp s = true → seek J s = some (fs, t) → JPath brk lp fs t
  | _, _, _, .label _ s, _, _, hj, h | _, _, _, .case _ _ s, _, _, hj, h | _, _, _, .default s, _, _, hj, h => by
    simp only [seek] at h
    split at h
    · cases h; exact hj
    · exact seek_jpath s hj h
  | _, _, _, .block xs ⟨ss⟩, _, _, hj, h => by
    simp only [seek, seekArr, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (seekList_jpath ss (jumpsList_mem hj) h' : JPath _ _ fs' t')
  | J, _, _, .ite _ t e, _, _, hj, h => by
    simp only [Typed.jumps, Bool.and_eq_true] at hj
    simp only [seek] at h
    cases ht : seek J t with
    | some p => rw [ht] at h; cases h; exact seek_jpath t hj.1 ht
    | none => rw [ht] at h; exact seek_jpath e hj.2 h
  | _, _, _, .while _ b, _, _, hj, h | _, _, _, .doWhile b _, _, _, hj, h | _, _, _, .for _ _ b _, _, _, hj, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hj, (seek_jpath b hj h' : JPath _ _ fs' t')⟩
  | _, _, _, .switch _ b, _, _, hj, h => by
    simp only [seek] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs', t'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (seek_jpath b hj h' : JPath _ _ fs' t')
    · cases h
  | _, _, _, .expr _, _, _, _, h | _, _, _, .init _ _, _, _, _, h | _, _, _, .goto _, _, _, _, h
  | _, _, _, .break, _, _, _, h | _, _, _, .continue, _, _, _, h | _, _, _, .ret _, _, _, _, h
  | _, _, _, .null, _, _, _, h => by simp [seek] at h

theorem seekList_jpath : ∀ {J : JumpTo} {brk lp : Bool} (ss : List Stmt) {fs : List PathFrame} {t : Stmt},
    (∀ s ∈ ss, Typed.jumps brk lp s = true) → seekList J ss = some (fs, t) → JPath brk lp fs t
  | _, _, _, [], _, _, _, h => by simp [seekList] at h
  | _, _, _, s :: ss, _, _, hj, h => by
    simp only [seekList] at h
    split at h
    · rename_i fs' t' hs
      cases h
      exact ⟨fun s' hs' => hj s' (List.mem_cons_of_mem _ hs'), seek_jpath s (hj s (List.mem_cons_self ..)) hs⟩
    · exact seekList_jpath ss (fun s' hs' => hj s' (List.mem_cons_of_mem _ hs')) h
end

theorem selectCase_jpath {brk lp : Bool} {n : Int} {body t : Stmt} {fs : List PathFrame}
    (hj : Typed.jumps brk lp body = true) (h : selectCase n body = some (fs, t)) : JPath brk lp fs t := by
  unfold selectCase at h
  cases hc : seek (.case n) body with
  | some p => rw [hc] at h; cases h; exact seek_jpath body hj hc
  | none => rw [hc] at h; exact seek_jpath body hj h

/-- Entering a path keeps the jump invariant. -/
theorem enter_jk {a : Act} {m : Mem} {fs : List PathFrame} {k : Cont} {a' : Act} {m' : Mem} {k' : Cont}
    (h : Enter L a m fs k a' m' k') :
    ∀ {t : Stmt}, JPath k.inBrk k.inLoop fs t → JK k → JK k' ∧ Typed.jumps k'.inBrk k'.inLoop t = true := by
  induction h with
  | nil => exact fun hp hk => ⟨hk, hp⟩
  | seq _ ih => exact fun hp hk => ih hp.2 ⟨hp.1, hk⟩
  | loopWhile _ ih | loopDo _ ih | loopFor _ ih => exact fun hp hk => ih hp.2 ⟨hp.1, hk⟩
  | endSwitch _ ih => exact fun hp hk => ih hp hk
  | block _ _ ih => exact fun hp hk => ih hp hk

/-- The kept part of a path keeps the jump invariant. -/
theorem keptPart_jk {a : Act} {keep : List BlockId} : ∀ {fs : List PathFrame} {k : Cont} {t : Stmt},
    JPath k.inBrk k.inLoop fs t → JK k →
      JK (keptPart a keep fs k).1 ∧ JPath (keptPart a keep fs k).1.inBrk (keptPart a keep fs k).1.inLoop
        (keptPart a keep fs k).2 t
  | [], _, _, hp, hk => ⟨hk, hp⟩
  | .seq rest :: fs, k, _, hp, hk => keptPart_jk (fs := fs) (k := .seq rest k) hp.2 ⟨hp.1, hk⟩
  | .loopWhile c b :: fs, k, _, hp, hk => keptPart_jk (fs := fs) (k := .loopWhile c b k) hp.2 ⟨hp.1, hk⟩
  | .loopDo b c :: fs, k, _, hp, hk => keptPart_jk (fs := fs) (k := .loopDo b c k) hp.2 ⟨hp.1, hk⟩
  | .loopFor c st b _ :: fs, k, _, hp, hk => keptPart_jk (fs := fs) (k := .loopFor c st b _ k) hp.2 ⟨hp.1, hk⟩
  | .endSwitch :: fs, k, _, hp, hk => keptPart_jk (fs := fs) (k := .endSwitch k) hp hk
  | .block xs :: fs, k, _, hp, hk => by
    simp only [keptPart]
    cases keptOf a keep xs with
    | none => exact ⟨hk, hp⟩
    | some bs => exact keptPart_jk (fs := fs) (k := .endBlock bs k) hp hk

/-- **A `goto`'s kept part** keeps the jump invariant, the rest of its
path too: the path is the label's in the statement the function runs
(`entryS`), whose jumps are the body's (`jumps_volEntry`). -/
theorem goto_jk (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {l : String} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {fs : List PathFrame} {t : Stmt} {k₁ : Cont} {rest : List PathFrame}
    (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L (.stmt (.goto l) k a stk m) bf) (hseek : seek (.label l) (entryS a.body) = some (fs, t))
    (hkp : keptPart a k.scopes fs k.base = (k₁, rest)) : JK k₁ ∧ JPath k₁.inBrk k₁.inLoop rest t := by
  obtain ⟨-, hact, P, B, hP, -, hk⟩ := hs
  replace hk := goodK_of hk (by nostop)
  obtain ⟨-, hjb, -⟩ := body_good hU hvv hact hP
  have hj : Typed.jumps false false (entryS a.body) = true := by
    unfold entryS; split
    · rw [jumps_volEntry]; exact hjb
    · exact hjb
  have hp := seek_jpath _ hj hseek
  obtain ⟨bs, hbase, -, -⟩ := GoodKAt.base hk
  have := keptPart_jk (a := a) (keep := k.scopes) (fs := fs) (k := k.base) (t := t)
    (by rw [hbase]; exact hp) (by rw [hbase]; trivial)
  rw [hkp] at this; exact this

theorem JF.recordEv {stk : List Frame} (h : ∀ f ∈ stk, JF f) (ev : Event) : ∀ f ∈ C.recordEv stk ev, JF f := by
  match stk, h with
  | .pending .. :: stk, h =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h f (List.mem_cons_of_mem _ hf)
  | [], h => exact h
  | .internal e c k a :: stk, h =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h _ (List.mem_cons_self ..)
    · exact JF.recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev f hf
  | .asm .. :: _, h => exact ((h _ (List.mem_cons_self ..)) : False).elim

theorem JF.recordEvs : ∀ {stk : List Frame} (evs : List Event), (∀ f ∈ stk, JF f) → ∀ f ∈ evs.foldl C.recordEv stk, JF f
  | _, [], h => h
  | _, ev :: evs, h => by simpa using JF.recordEvs evs (JF.recordEv h ev)

/-- A function of the units has its jumps where `Typed.jumps` puts them:
every `continue` inside a loop of the body, every `break` inside a loop
or a `switch` of it (C17 6.8.6.2p1, 6.8.6.3p1). `goto` is checked
separately (`func_gotos`). -/
theorem fun_jumps (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) : Typed.jumps false false body.body = true := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  exact func_jumps (checkAt_func (hU.checkAt hPm) hd hbd)

/-- So does its entry statement (`entryS`), with the same guarantee:
`C.volEntry`'s initialisations have no `break` or `continue`
(`jumps_volEntry`). -/
theorem fun_jumpsE (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) : Typed.jumps false false (entryS body) = true := by
  unfold entryS; split
  · rw [jumps_volEntry]; exact fun_jumps hU hdef
  · exact fun_jumps hU hdef

theorem fun_jumpsV (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) : Typed.jumps false false (volEntry body) = true := by
  rw [jumps_volEntry]; exact fun_jumps hU hdef

/-- Preservation of the jump invariant from a state of `SInvGR`. -/
theorem JInv.step_gr (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {log : List Event} {s s' : State} {l : Option Event} (h : Step L E log s l s')
    (hs : SInvGR fl vo va am mem L bf s) (hj : JInv s) : JInv s' := by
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
  | block => exact ⟨jumps_null, ⟨jumpsArr_mem (by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1), hj.2.1⟩, hj.2.2⟩
  | blockUB => trivial
  | trap => trivial
  -- The VLA statements: a bound's evaluation and store and the
  -- declarations of variably modified objects keep the continuation; the
  -- storage statements are not in the units (`Stmt.hasVlaStore`).
  | vlaBoundS => exact ⟨trivial, hj.2⟩
  | vlaBoundV | vmDeclS | vmStaticS => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | vlaAllocS | vlaFreeS | vlaExitS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hs
    cases va
    · simp [GoodSAt, Typed.stmt] at hg
    · exact absurd (hg.vguard rfl) (by simp [Stmt.hasVlaStore])
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, -, hc, -⟩ := hs
    exact hc.elim
  | vlaBoundUB | vlaAllocUB | allocaUB => trivial
  | alloca _ hb _ hp =>
    obtain ⟨-, -, -, -, -, he, -⟩ := hs
    exact (not_GR_alloca hb (plugRet_GR hp he).1).elim
  | initS | initAgg => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initNil => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initStore => exact ⟨trivial, hj.2.1, hj.2.2⟩
  | initZero => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initZeroVol => exact ⟨jumps_null, hj.2.1, JF.recordEv hj.2.2 _⟩
  | initZeroSplit => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initString => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initStoreBF => exact ⟨trivial, hj.2.1, hj.2.2⟩
  | initZeroBF => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  -- The order of an initialiser list's values (issue #688).
  | initEarly | initSlotsEarly => exact ⟨trivial, hj.2.1, hj.2.2⟩
  | initSlotsSplit => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initHoldV | initSlotsStep | initSlotsNil => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initSlotsHeld | initSlotsHeldBF => exact ⟨trivial, hj.2.1, hj.2.2⟩
  | iteS => exact ⟨by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1, hj.2⟩
  | whileS | forS => exact ⟨by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1, hj.2⟩
  | doS | forNone =>
    exact ⟨by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1, ⟨by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1, hj.2.1⟩, hj.2.2⟩
  | breakS hb => exact ⟨jumps_null, hj.2.1.breakOut hb, hj.2.2⟩
  | continueS hb => exact ⟨jumps_null, hj.2.1.continueAt hb, hj.2.2⟩
  | retNone => exact hj.2.2
  | retSome => exact ⟨trivial, hj.2⟩
  | switchS | caseS | defaultS => exact ⟨hj.1, hj.2⟩
  | labelS => exact ⟨hj.1, hj.2⟩
  | gotoLeave hseek hkp _ => exact ⟨rfl, (goto_jk hU hvv hs hseek hkp).1, hj.2.2⟩
  | gotoS hseek hkp _ hen =>
    obtain ⟨hk₁, hp⟩ := goto_jk hU hvv hs hseek hkp
    obtain ⟨hk', ht⟩ := enter_jk hen hp hk₁
    exact ⟨ht, hk', hj.2.2⟩
  | gotoUB => trivial
  | gotoInLeave hf _ _ | gotoInS hf _ _ _ =>
    obtain ⟨-, -, P, B, -, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    rw [goodK_seekIn hk] at hf; cases hf
  | gotoInUB | stmtExprUB => trivial
  | stmtExprS _ hp _ =>
    obtain ⟨-, -, -, -, -, he, -⟩ := hs
    cases (plug_GR hp he).1 with
    | src he => cases he with
      | node hk => simp [kidsOf] at hk
      | vm hk => simp [vmKids] at hk
  | stmtExprEnd =>
    obtain ⟨-, -, P, B, -, -, hk⟩ := hs
    rcases hk with hk | ⟨h, -⟩
    · cases hk.2.1
    · cases h
  | stmtExprVoid => exact ⟨hj.2.1.1, hj.2.1.2, hj.2.2⟩
  | stmtExprVal | stmtExprLoc => exact ⟨hj.2.1.1, hj.2.1.2, hj.2.2⟩
  | nullSwitch | switchSkip => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | @switchV n fp body k a stk m fs t a' m' k' hsel hent =>
    obtain ⟨hk', ht⟩ := enter_jk hent (selectCase_jpath (brk := true) (lp := k.inLoop) hj.1 hsel) hj.2.1
    exact ⟨ht, hk', hj.2.2⟩
  | switchEnterUB | switchUB => trivial
  | exprStep => exact hj
  | exprUB | exprUBSome | exprConflictUB | callUB | callPreUB | callPreCompUB => trivial
  | vol => exact ⟨hj.1, hj.2.1, JF.recordEv hj.2.2 _⟩
  | volUB => trivial
  | volRMW => exact ⟨hj.1, hj.2.1, JF.recordEvs _ hj.2.2⟩
  | volRMWUB | volRMWReadConflictUB | asmVolRMWConflictUB | asmVolRMWConflictTmpsUB => trivial
  | atomic => exact hj
  | atomicVol => exact ⟨hj.1, hj.2.1, JF.recordEv hj.2.2 _⟩
  | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome => trivial
  | call _ hc =>
    cases hc with
    | placeRefused | placeMemRefused => trivial
    -- A call returned in memory: its frame keeps the caller's
    -- continuation, given the temporary.
    | internalMem _ _ _ _ _ _ _ hdef =>
      exact ⟨by simpa [Cont.inLoop, Cont.inBrk] using fun_jumps hU hdef, trivial, fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact JF_addTmp _ ⟨hj.1, hj.2.1⟩
        · exact hj.2.2 f hf⟩
    | internalMemVol _ _ _ _ _ _ _ hdef =>
      exact ⟨by simpa [Cont.inLoop, Cont.inBrk] using fun_jumpsV hU hdef, trivial, fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact JF_addTmp _ ⟨hj.1, hj.2.1⟩
        · exact hj.2.2 f hf⟩
    | internalVol _ _ _ _ _ _ _ hdef =>
      exact ⟨by simpa [Cont.inLoop, Cont.inBrk] using fun_jumpsV hU hdef, trivial, fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨hj.1, hj.2.1⟩
        · exact hj.2.2 f hf⟩
    | internalVa _ _ _ _ _ _ _ hdef =>
      exact ⟨by simpa [Cont.inLoop, Cont.inBrk, entryS] using fun_jumpsE hU hdef, trivial, fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨hj.1, hj.2.1⟩
        · exact hj.2.2 f hf⟩
    | internal _ _ _ _ _ _ _ hdef =>
      exact ⟨by simpa [Cont.inLoop, Cont.inBrk] using fun_jumps hU hdef, trivial, fun f hf => by
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨hj.1, hj.2.1⟩
        · exact hj.2.2 f hf⟩
    | externalMem =>
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact JF_addTmp _ ⟨hj.1, hj.2.1⟩
      · exact hj.2.2 f hf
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
    · exact ⟨by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1, hj.2.1, hj.2.2⟩
    · exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | forStepV => exact ⟨by simpa [Typed.jumps, JC, Cont.inLoop, Cont.inBrk] using hj.1, hj.2.1, hj.2.2⟩
  | condUB => trivial
  | retV => exact hj.2.2
  | retMissingUB => trivial
  | initV => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initVol => exact ⟨jumps_null, hj.2.1, JF.recordEv hj.2.2 _⟩
  | initVolUB | initVolCplxUB => trivial
  | initIndet | initNullptr | pragmaS => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | retNoreturnUB | initNullptrUB | extRetNoreturnUB => trivial
  | initUB => trivial
  | initBFV => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initBFIndet => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initBFUB => trivial
  | initAggV => exact ⟨jumps_null, hj.2.1, hj.2.2⟩
  | initAggUB | exprAggUB => trivial
  | retInternal | retInternalMem | retInternalMemMissing =>
    have hf := hj _ (List.mem_cons_self ..)
    exact ⟨hf.1, hf.2, fun f h => hj f (List.mem_cons_of_mem _ h)⟩
  -- The end of the temporaries drops them from the base.
  | @tmpsEnd _ bs _ k =>
    rw [JInv, (jumps_dropBase bs k).1, (jumps_dropBase bs k).2.1]
    exact ⟨hj.1, (jumps_dropBase bs k).2.2.2 hj.2.1, hj.2.2⟩
  | retIndetUB => trivial
  | retOut | retOutMem | retOutMemMissing => exact JF.recordEv hj _
  | initZeroVolUB | initZeroBFUB | envPlaceUB => trivial
  | retOutUB | retOutShareUB | retOutRefused | retOutMemRefused | retOutMemMissingRefused | retOutMemShareUB
    | retOutMemMissingShareUB | retOutMemGone => trivial
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmS | asmS0 => simp [SInvGR, SInvAt, GoodSAt, Typed.stmt] at hs
  | asmNext | asmEnter => simp [SInvGR, GoodCAt] at hs
  | asmRet | asmStep => exact ((hj _ (List.mem_cons_self ..)) : False).elim
  | asmIdle => exact hj
  | asmConflictUB | asmConflictTmpsUB | asmUB | asmVolUB | asmS0UB | asmPlaceUB | asmS0PlaceUB | asmStoreUB | asmRetVolUB | asmBad | asmTrap => trivial
  | extRet =>
    have hf := hj _ (List.mem_cons_self ..)
    exact ⟨hf.1, hf.2, fun f h => hj f (List.mem_cons_of_mem _ h)⟩
  | callIn _ ht =>
    obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht
    exact ⟨by simpa [Cont.inLoop, Cont.inBrk] using fun_jumps hU hdef, trivial, JF.recordEv hj _⟩
  | callInVol _ ht =>
    obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht
    exact ⟨by simpa [Cont.inLoop, Cont.inBrk] using fun_jumpsV hU hdef, trivial, JF.recordEv hj _⟩
  | callInUB => trivial
  | exit | abort => trivial
  | envIdle => exact hj
  | envStep =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have := hj _ (List.mem_cons_self ..); exact this
    · exact hj f (List.mem_cons_of_mem _ hf)
  | envBad => trivial
  | emitCons | emitNil => exact hj

mutual
/-- A statement a statement expression at statement position may have
has no `break` or `continue` (`seStmtOk`). -/
theorem seStmtOk_jumps {brk lp : Bool} : ∀ {s : Stmt}, seStmtOk s = true → Typed.jumps brk lp s = true
  | .expr _, _ | .null, _ => by simp [Typed.jumps]
  | .block xs ⟨ss⟩, h => by
    simp only [seStmtOk, seStmtsOk, Bool.and_eq_true] at h
    simp only [Typed.jumps, Typed.jumpsArr]
    exact seStmtListOk_jumps h.2
  | .ite _ t e, h => by
    simp only [seStmtOk, Bool.and_eq_true] at h
    simp [Typed.jumps, seStmtOk_jumps h.1, seStmtOk_jumps h.2]
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [seStmtOk] at h
    simp [Typed.jumps, seStmtOk_jumps h]
  | .init .., h | .switch .., h | .case .., h | .default _, h | .label .., h | .goto _, h | .computedGoto _, h
  | .break, h | .continue, h | .ret _, h | .vlaBound .., h | .vlaAlloc .., h | .vlaFree _, h | .vlaExit .., h
  | .vmDecl _, h | .vmStatic .., h | .asm .., h | .pragma _, h => by simp [seStmtOk] at h

theorem seStmtListOk_jumps {brk lp : Bool} : ∀ {ss : List Stmt}, seStmtListOk ss = true →
    Typed.jumpsList brk lp ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [seStmtListOk, Bool.and_eq_true] at h
    simp [Typed.jumpsList, seStmtOk_jumps h.1, seStmtListOk_jumps h.2]
end

/-- **Preservation** of the jump invariant. -/
theorem JInv.step (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {log : List Event} {s s' : State} {l : Option Event} (h : Step L E log s l s')
    (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s bf) (hj : JInv s) (hvv : va = true → vo = false ∧ am = false := by simp) : JInv s' := by
  cases s with
  | expr e c k a stk m =>
    obtain ⟨hm, hact, P, B, hP, he | ⟨rfl, E₀, body, hpre, hv, hg⟩, hh, hnb, hn, hc | ⟨hc, -, hr⟩, hk⟩ := hs
    · exact JInv.step_gr hU hvv h ⟨hm, hact, P, B, hP, he, hh, hnb, hn, hc, hk⟩ hj
    · subst hc
      rcases retMem_step hr h with rfl | ⟨-, -, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · trivial
      · exact hj
      · exact hj.2.2
    · rcases sePre_step hpre hv h with rfl | ⟨-, e₂, rfl, -⟩ | ⟨-, e', rfl, -⟩
      · trivial
      · exact hj
      · obtain ⟨-, hok⟩ := hg.view hv
        exact ⟨jumps_null, ⟨jumpsList_mem (seStmtListOk_jumps hok), trivial, hj.2.1⟩, hj.2.2⟩
    · cases hc
  | _ => exact JInv.step_gr (vo := vo) hU hvv h hs hj

/-- Every state reachable from one satisfying both invariants satisfies
them. -/
theorem SJInvAt.star (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {s s' : State × List Event} {tr : List Event} (h : Star (openLTS L E) s tr s')
    (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s.1 bf ∧ JInv s.1) (hvv : va = true → vo = false ∧ am = false := by simp) :
    SInvAt ⟨fl, vo, va, am, mem⟩ L s'.1 bf ∧ JInv s'.1 := by
  induction h with
  | refl => exact hs
  | step h₁ _ ih => exact ih ⟨SInvAt.step hU h₁.1 hs.1 hvv, JInv.step hU h₁.1 hs.1 hs.2 hvv⟩

/-- A startup memory satisfies both invariants. -/
theorem sjInv_init {m₀ : Mem} (h : InitMemUpTo L m₀) : SInvAt ⟨fl, vo, va, am, mem⟩ L (.wait [] m₀) bf ∧ JInv (.wait [] m₀) :=
  ⟨sInv_init h, fun _ h => by cases h⟩

end VerifiedCC.Proof.Progress
