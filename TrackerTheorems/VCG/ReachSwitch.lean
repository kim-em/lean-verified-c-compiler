/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachRules

/-!
# Reach rules for `switch`

A `switch (c) body` (C11 6.8.4.2; `Step.switchS`, `Step.switchV`,
`Step.switchSkip`) evaluates its controlling expression, then jumps to
the statement `selectCase` finds in `body` for the value (the matching
`case`, else `default`), entering the frames on the way (`Enter`) on top
of `Cont.endSwitch k`; with no matching `case` and no `default`, none of
the body runs (`Step.switchSkip`, 6.8.4.2p5). A `case` or `default` label
reached in order runs its statement (`Step.caseS`, `Step.defaultS`:
fall-through). `break` leaves the innermost enclosing loop or `switch`
(6.8.6.3p2): `Cont.breakOut` stops at the first loop or `endSwitch` frame
it meets, so a `break` directly in the `switch` body (not inside a loop
in it) leaves the `switch`, and the existing `reach_break` applies. The
end of the body continues after the `switch` (`Step.nullSwitch`).

The rules have `reach_ite`'s shape: `hIK` first, `I` at the first state,
the continuation given `I` at its own. The controlling expression is pure
(`pureVal`).

* `reach_switch`: any selected path for which the caller supplies its
  entry (`Enter`; without one, `Step.switchEnterUB` may apply instead);
  the blocks it enters are pushed above every
  protected block (`Kept.enter`), in a memory with no block at or above
  `next`, as in `reach_block`.
* `reach_switchK`: a path each of whose block frames has an empty list of
  automatic objects to allocate (`enterK`; a block with only `static`
  declarations has one too, its objects having static storage duration,
  6.2.4p3), the memory and the activation unchanged, so a frame passes
  through.
* `reach_switchSkip`: no `case` matches and there is no `default`.
* `reach_case`, `reach_default`, `reach_nullSwitch`.
* `breakOut_seq`, `breakOut_endBlock_nil`, `breakOut_endSwitch`: the
  `break` of a `switch` body, for `reach_break`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The continuation a jump enters along the frames `fs` (outermost
first) on top of `k`, when every `.block` frame on the way has an empty
list of automatic objects to allocate; none if a `.block` frame's list
is not empty. -/
def enterK : List PathFrame → Cont → Option Cont
  | [], k => some k
  | .seq rest :: fs, k => enterK fs (.seq rest k)
  | .loopWhile c b :: fs, k => enterK fs (.loopWhile c b k)
  | .loopDo b c :: fs, k => enterK fs (.loopDo b c k)
  | .loopFor c st b i :: fs, k => enterK fs (.loopFor c st b i k)
  | .endSwitch :: fs, k => enterK fs (.endSwitch k)
  | .block [] :: fs, k => enterK fs (.endBlock [] k)
  | .block (_ :: _) :: _, _ => none

section
variable {L : Linked}

/-- **A path whose block frames have empty allocation lists is entered**
in the same activation and memory. -/
theorem enterK_enter {a : Act} {m : Mem} : ∀ {fs : List PathFrame} {k k' : Cont}, enterK fs k = some k' →
    Enter L a m fs k a m k'
  | [], _, _, h => by cases h; exact .nil
  | .seq _ :: _, _, _, h => .seq (enterK_enter h)
  | .loopWhile .. :: _, _, _, h => .loopWhile (enterK_enter h)
  | .loopDo .. :: _, _, _, h => .loopDo (enterK_enter h)
  | .loopFor .. :: _, _, _, h => .loopFor (enterK_enter h)
  | .endSwitch :: _, _, _, h => .endSwitch (enterK_enter h)
  | .block [] :: _, _, _, h => .block .nil (enterK_enter h)
  | .block (_ :: _) :: _, _, _, h => by simp [enterK] at h

/-- **`Enter` is deterministic.** -/
theorem enter_det {a m fs k a₁ m₁ k₁ a₂ m₂ k₂} (h₁ : Enter L a m fs k a₁ m₁ k₁) (h₂ : Enter L a m fs k a₂ m₂ k₂) :
    a₁ = a₂ ∧ m₁ = m₂ ∧ k₁ = k₂ := by
  induction h₁ with
  | nil => cases h₂; exact ⟨rfl, rfl, rfl⟩
  | seq _ ih => cases h₂ with | seq h => exact ih h
  | loopWhile _ ih => cases h₂ with | loopWhile h => exact ih h
  | loopDo _ ih => cases h₂ with | loopDo h => exact ih h
  | loopFor _ ih => cases h₂ with | loopFor h => exact ih h
  | endSwitch _ ih => cases h₂ with | endSwitch h => exact ih h
  | block hal _ ih =>
    cases h₂ with
    | block hal' h =>
      obtain ⟨rfl, rfl, rfl⟩ := allocLocals_det hal hal'
      exact ih h

/-- Allocating a block's objects keeps the memory fresh, and `next` never decreases. -/
theorem allocLocals_fresh {a m xs a' m' bs} (h : AllocLocals L a m xs a' m' bs) :
    Mem.Fresh m → Mem.Fresh m' ∧ m.next ≤ m'.next := by
  induction h with
  | nil => intro hf; exact ⟨hf, Nat.le_refl _⟩
  | cons _ _ _ _ ih =>
    intro hf
    obtain ⟨hf', hle⟩ := ih (fresh_alloc hf)
    exact ⟨hf', Nat.le_trans (Nat.le_succ _) hle⟩

/-- Entering a path keeps the memory fresh, and `next` never decreases. -/
theorem enter_fresh {a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') :
    Mem.Fresh m → Mem.Fresh m' ∧ m.next ≤ m'.next := by
  induction h with
  | nil => intro hf; exact ⟨hf, Nat.le_refl _⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block hal _ ih =>
    intro hf
    obtain ⟨hf₁, hle₁⟩ := allocLocals_fresh hal hf
    obtain ⟨hf', hle⟩ := ih hf₁
    exact ⟨hf', Nat.le_trans hle₁ hle⟩

/-- **The blocks a jump enters are pushed** above every protected block,
in a memory with no block at or above `next`. -/
theorem Kept.enter {K : BlockId → Prop} {a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') :
    Mem.Fresh m → (∀ b, K b → b < m.next) → Kept K m m' := by
  induction h with
  | nil => intro _ _; exact Kept.refl _
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block hal _ ih =>
    intro hf hK
    obtain ⟨hf₁, hle₁⟩ := allocLocals_fresh hal hf
    exact (Kept.allocLocals hal hf hK).trans (ih hf₁ fun b hb => Nat.lt_of_lt_of_le (hK b hb) hle₁)

@[simp] theorem breakOut_seq {rest : List Stmt} {k : Cont} : (Cont.seq rest k).breakOut = k.breakOut := rfl
@[simp] theorem breakOut_endBlock_nil {k : Cont} : (Cont.endBlock [] k).breakOut = k.breakOut := by
  cases h : k.breakOut <;> simp [Cont.breakOut, h]
@[simp] theorem breakOut_endSwitch {k : Cont} : (Cont.endSwitch k).breakOut = some ([], k) := rfl

theorem notAsm_switchCond {body : Stmt} : NotAsm (.switchCond body) := by intro _ _ _ _ _ h; cases h

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

theorem only_switchS {c : Ast.Expr} {body : Stmt} {k a stk m} :
    Only L E log (.stmt (.switch c body) k a stk m) (.expr (.src c) (.switchCond body) k a stk m) :=
  ⟨.switchS, by intro l s hs; cases hs <;> simp_all⟩

/-- The value of the controlling expression jumps along a path it can enter. -/
theorem only_switchV {x : Int} {fp body k a stk m fs t a' m' k'} (hsel : selectCase x body = some (fs, t))
    (hen : Enter L a m fs (.endSwitch k) a' m' k') :
    Only L E log (.expr (.val (.int x) fp) (.switchCond body) k a stk m) (.stmt t k' a' stk m') := by
  refine ⟨.switchV hsel hen, ?_⟩
  intro l s hs
  cases hs with
  | switchV hsel' hen' =>
    rw [hsel] at hsel'; cases hsel'
    obtain ⟨rfl, rfl, rfl⟩ := enter_det hen hen'
    exact ⟨rfl, rfl⟩
  | switchSkip hsel' => rw [hsel] at hsel'; cases hsel'
  | switchEnterUB hsel' _ hn =>
    rw [hsel] at hsel'; cases hsel'
    exact absurd ⟨_, _, _, hen⟩ hn
  | switchUB hv => exact absurd rfl (hv x)
  | _ => exfalso; val_generic

/-- No `case` matches and there is no `default`: the body is skipped. -/
theorem only_switchSkip {x : Int} {fp body k a stk m} (hsel : selectCase x body = none) :
    Only L E log (.expr (.val (.int x) fp) (.switchCond body) k a stk m) (.stmt .null k a stk m) := by
  refine ⟨.switchSkip hsel, ?_⟩
  intro l s hs
  cases hs with
  | switchV hsel' _ => rw [hsel] at hsel'; cases hsel'
  | switchSkip _ => exact ⟨rfl, rfl⟩
  | switchEnterUB hsel' _ _ => rw [hsel] at hsel'; cases hsel'
  | switchUB hv => exact absurd rfl (hv x)
  | _ => exfalso; val_generic

/-- The controlling expression evaluated to `x`, the value's only successor `s'`. -/
theorem reach_switchTo (hIK : IKeep I K) {c : Ast.Expr} {body : Stmt} {k a stk m} {x : Int} {s' : State} {m' : Mem}
    (hv : pureVal ⟨L, a⟩ m c = some x) (hV : ∀ fp, Only L E log (.expr (.val (.int x) fp) (.switchCond body) k a stk m) s')
    (hm' : memOf s' = some m') (hkm : Kept K m m') (hI : I (.stmt (.switch c body) k a stk m, log))
    (h : I (s', log) → Reach (openLTS L E) I W Q (s', log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c body) k a stk m, log) := by
  refine Only.reachSame hIK only_switchS rfl rfl hI fun hI₀ =>
    reach_pure hIK notAsm_switchCond (by simp [hv]) hI₀ ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩ hI₁
  rw [hv] at hv'; cases hv'
  exact Only.reachI hIK (hV fp) rfl hm' hkm hI₁ h

/-- **`switch (c) body`** of a pure controlling expression, its value `x`
selecting the target `t` along the frames `fs` (`selectCase`), which the
jump enters (`Enter`), the blocks it enters pushed above every protected
block. -/
theorem reach_switch (hIK : IKeep I K) {c : Ast.Expr} {body : Stmt} {k a stk m} {x : Int}
    {fs : List PathFrame} {t : Stmt} {a' : Act} {m' : Mem} {k' : Cont}
    (hv : pureVal ⟨L, a⟩ m c = some x) (hsel : selectCase x body = some (fs, t))
    (hen : Enter L a m fs (.endSwitch k) a' m' k') (hf : Mem.Fresh m) (hK : ∀ b, K b → b < m.next)
    (hI : I (.stmt (.switch c body) k a stk m, log))
    (h : I (.stmt t k' a' stk m', log) → Reach (openLTS L E) I W Q (.stmt t k' a' stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c body) k a stk m, log) :=
  reach_switchTo hIK hv (fun _ => only_switchV hsel hen) rfl (Kept.enter hen hf hK) hI h

/-- **`switch (c) body`** jumping along a path each of whose block frames
has an empty list of automatic objects to allocate (`enterK`): the target
runs in the same activation and memory. -/
theorem reach_switchK (hIK : IKeep I K) {c : Ast.Expr} {body : Stmt} {k a stk m} {x : Int}
    {fs : List PathFrame} {t : Stmt} {k' : Cont}
    (hv : pureVal ⟨L, a⟩ m c = some x) (hsel : selectCase x body = some (fs, t))
    (hk : enterK fs (.endSwitch k) = some k') (hI : I (.stmt (.switch c body) k a stk m, log))
    (h : I (.stmt t k' a stk m, log) → Reach (openLTS L E) I W Q (.stmt t k' a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c body) k a stk m, log) :=
  reach_switchTo hIK hv (fun _ => only_switchV hsel (enterK_enter hk)) rfl (Kept.refl m) hI h

/-- **`switch (c) body` with no matching `case` and no `default`**: none
of the body runs. -/
theorem reach_switchSkip (hIK : IKeep I K) {c : Ast.Expr} {body : Stmt} {k a stk m} {x : Int}
    (hv : pureVal ⟨L, a⟩ m c = some x) (hsel : selectCase x body = none)
    (hI : I (.stmt (.switch c body) k a stk m, log))
    (h : I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.switch c body) k a stk m, log) :=
  reach_switchTo hIK hv (fun _ => only_switchSkip hsel) rfl (Kept.refl m) hI h

/-- **A `case` label** runs its statement (reached by the jump, or in
order: fall-through). -/
theorem reach_case (hIK : IKeep I K) {lo hi : Int} {s : Stmt} {k a stk m}
    (hI : I (.stmt (.case lo hi s) k a stk m, log))
    (h : I (.stmt s k a stk m, log) → Reach (openLTS L E) I W Q (.stmt s k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.case lo hi s) k a stk m, log) :=
  Only.reachSame hIK ⟨.caseS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI h

/-- **A `default` label** runs its statement. -/
theorem reach_default (hIK : IKeep I K) {s : Stmt} {k a stk m}
    (hI : I (.stmt (.default s) k a stk m, log))
    (h : I (.stmt s k a stk m, log) → Reach (openLTS L E) I W Q (.stmt s k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.default s) k a stk m, log) :=
  Only.reachSame hIK ⟨.defaultS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI h

/-- **The end of a `switch` body** continues after the `switch`. -/
theorem reach_nullSwitch (hIK : IKeep I K) {k a stk m} (hI : I (.stmt .null (.endSwitch k) a stk m, log))
    (h : I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.endSwitch k) a stk m, log) :=
  Only.reachSame hIK ⟨.nullSwitch, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI h

end

end VerifiedCC.Logic.VCG
