/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbZeroAsg
import TrackerTheorems.VCG.Examples.IncLAmb

/-!
# updatecan's `i = samerows, ph = GRAPHROW(canong,samerows,M)` through `canong`'s ambiguity

The for-init of naugraph.c:154 in the tracked x86-64 configuration (`WORDSIZE = 64`, `MAXN = 0`:
`set` is 8 bytes and `GRAPHROW` is `GRAPHROW0`, the multiplied index), in `int` and `set *`, with `canong`'s value
an uncommitted ambiguity `.amb b₁ b₂ j .whole` (the model's representation of a `malloc` result
whose address is both one past the end of `b₁` and the start of `b₂`) and the value of
`M*(size_t)samerows` (`i₂`) taken as given:

* `asg154_freed`: `ph = pa + i₂` alone with the offset 0 and `b₁` freed
  (`reach_vcg_assignAmbZero`): `ph` holds the start of `b₂`.
* `init154_zero`: the for-init with `samerows = 0`, both blocks alive
  (`reach_vcg_asgIntPtrAmbZero`): `ph` holds the ambiguity itself and its class stays
  uncommitted.
* `init154_pos`: the for-init with `samerows = z` and `M*(size_t)samerows` evaluating to
  `y > 0` (`reach_vcg_asgIntPtrAmbUp`): `i` holds `z`, `ph` holds `.blk b₂ (8 y) .whole`, and
  the class is committed to `b₂`.
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbZeroAsgEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG
  LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.IncLvEx VerifiedCC.Logic.VCG.Examples.IncLAmb

/-- `ph = pa + i₂`, in `set *`. -/
abbrev asg154 (pa i₂ : Ast.Expr) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.assign (.mk (.var (.local "ph")) tPSet .lvalue l₁) (upR pa i₂ 8 tPSet .rvalue l₂)) tPSet .rvalue l₃

/-- `i = samerows, ph = pa + i₂`: updatecan's for-init at naugraph.c:154, `pa` standing for
`(set*)canong` and `i₂` for `M*(size_t)samerows` (the `GRAPHROW0` index). -/
abbrev init154 (pa i₂ : Ast.Expr) (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos) : Ast.Expr :=
  .mk (.comma (.mk (.assign (.mk (.var (.local "i")) tI .lvalue l₁) (rdV "samerows" l₂ l₃)) tI .rvalue l₄)
    (asg154 pa i₂ l₅ l₆ l₇)) tPSet .rvalue l₈

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos}

/-- **`ph = pa + i₂` with the offset 0 and `canong`'s lower block freed**: `ph` holds the start
of `b₂` after it, every block below `M.next` other than `ph`'s slot is as in `M`, and every
choice is as it was. -/
theorem asg154_freed (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sp : Slot}
    (hlp : look S "ph" = some sp) (hlayp : sp.lay = .ptr) (hlop : LayOK L A tPSet .ptr)
    {pa i₂ : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat}
    (hq : ptrVal ⟨L, A⟩ M pa = some (.amb b₁ b₂ j .whole)) (hj : M.choiceOf j = none)
    (hy : pureVal ⟨L, A⟩ M i₂ = some 0) {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hd : M.aliveB b₁ = false)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asg154 pa i₂ l₁ l₂ l₃)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S "ph" (.ptr (.blk b₂ 0 .whole))) M' → KeptOut [sp.b] M M' →
      (∀ j', M'.choiceOf j' = M.choiceOf j') →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg154 pa i₂ l₁ l₂ l₃)) k A stk M, log) := by
  have hn : M.norm (.amb b₁ b₂ j .whole) = .blk b₂ 0 .whole := by
    have h₂ : M.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
    simp [Mem.norm, hj, hd, h₂]
  exact reach_vcg_assignAmbZero hIK hF hlp hlayp hlop hq hj hy hb hal hob (by simp) hK hI
    fun M' hF' hko hc hI' => h M' (by rw [← hn]; exact hF') hko hc hI'

/-- **updatecan's for-init with `samerows = 0`**, both of `canong`'s blocks alive: `ph` holds
the ambiguity itself after it, its class stays uncommitted (every choice as it was), and every
block below `M.next` other than the two slots is as in `M`. -/
theorem init154_zero (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "i" = some s)
    (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    (hv : pureVal ⟨L, A⟩ M (rdV "samerows" l₂ l₃) = some 0)
    {sp : Slot} (hlp : look (upd S "i" (.int 0)) "ph" = some sp) (hlayp : sp.lay = .ptr)
    (hlop : LayOK L A tPSet .ptr) {pa i₂ : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat}
    (hq : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int 0)) M₁ → KeptOut [s.b] M M₁ →
      ptrVal ⟨L, A⟩ M₁ pa = some (.amb b₁ b₂ j .whole)) (hj : M.choiceOf j = none)
    (hy : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int 0)) M₁ → KeptOut [s.b] M M₁ → pureVal ⟨L, A⟩ M₁ i₂ = some 0)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) (h₁ : M.aliveB b₁ = true) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (init154 pa i₂ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S "i" (.int 0)) "ph" (.ptr (.amb b₁ b₂ j .whole))) M' →
      KeptOut [s.b, sp.b] M M' → M'.choiceOf j = none → (∀ j', M'.choiceOf j' = M.choiceOf j') →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (init154 pa i₂ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) k A stk M, log) := by
  have hn : M.norm (.amb b₁ b₂ j .whole) = .amb b₁ b₂ j .whole := by
    have h₂ : M.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
    simp [Mem.norm, hj, h₁, h₂]
  exact reach_vcg_asgIntPtrAmbZero hIK hF hl hlay hlo hv (by decide) hlp hlayp hlop hq hj hy hb hne hal hob
    (by simp) hK hI fun M' hF' hko hc hI' => h M' (by rw [← hn]; exact hF') hko (by rw [hc]; exact hj) hc hI'

/-- **updatecan's for-init with `samerows = z` and `M*(size_t)samerows` evaluating to `y > 0`**:
`i` holds `z` (wrapped, `v'`) and `ph` holds `.blk b₂ (8 y) .whole` after it, over the frame after
the commit; every block below `M.next` other than the two slots is as in the committed memory;
`canong`'s class is committed to `b₂`. -/
theorem init154_pos (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {s : Slot} (hl : look S "i" = some s)
    (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4)) {z : Int}
    (hv : pureVal ⟨L, A⟩ M (rdV "samerows" l₂ l₃) = some z) {v' : Int} (hw : wrapInt true 4 z = v')
    {sp : Slot} (hlp : look (upd S "i" (.int v')) "ph" = some sp) (hlayp : sp.lay = .ptr)
    (hlop : LayOK L A tPSet .ptr) {pa i₂ : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat}
    (hq : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int v')) M₁ → KeptOut [s.b] M M₁ →
      ptrVal ⟨L, A⟩ M₁ pa = some (.amb b₁ b₂ j .whole)) (hj : M.choiceOf j = none) {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int v')) M₁ → KeptOut [s.b] M M₁ → pureVal ⟨L, A⟩ M₁ i₂ = some y)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hy0 : 0 < y) (hks : y * 8 ≤ blk.size) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (init154 pa i₂ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j .whole) true) A
        (upd (upd S "i" (.int v')) "ph" (.ptr (.blk b₂ (y * 8).toNat .whole))) M' →
      KeptOut [s.b, sp.b] (M.commit (.amb b₁ b₂ j .whole) true) M' →
      (∀ b, K b → b < (m₀.commit (.amb b₁ b₂ j .whole) true).next) → M'.choiceOf j = some true →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (init154 pa i₂ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) k A stk M, log) :=
  reach_vcg_asgIntPtrAmbUp hIK hF hl hlay hlo hv hw hlp hlayp hlop hq hj hy hb hne hal hob (Int.mul_pos hy0 (by decide)) hks hK hI
    fun M' hF' hko hK' hc hI' => h M' hF' hko hK' hc hI'

end

end VerifiedCC.Logic.VCG.Examples.AmbZeroAsgEx
