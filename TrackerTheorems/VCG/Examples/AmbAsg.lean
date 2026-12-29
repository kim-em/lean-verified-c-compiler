/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbAsg
import TrackerTheorems.VCG.Examples.IncLAmb
import TrackerTheorems.VCG.Examples.AmbUp
import TrackerTheorems.VCG.RdAsgCmp

/-!
# updatecan's `i = samerows, ph = GRAPHROW(canong,samerows,M)` through `canong`'s ambiguity

The for-init of naugraph.c:154 in the tracked x86-64 configuration (`WORDSIZE = 64`, `MAXN = 0`:
`set` is 8 bytes and `GRAPHROW` is `GRAPHROW0`, the multiplied index), exactly as the frontend
gives it, by `rfl` in `TrackerTheorems.NautyCanon.naugraph`: `stmts154` collects `init154` at line
154 of updatecan (`stmtsAt`, `Examples/AmbUp.lean`), and `loop154_eq` places it as the first
clause of the `for` at lines 154–155, in the loop's own block before the loop. Its operands
are `pa154`, `(set*)canong`, and `i154`, `m*(size_t)samerows` (`m` converted to `size_t`, an
unsigned 64-bit product). `canong`'s value is an uncommitted ambiguity `.amb b₁ b₂ j .whole` (the
model's representation of a `malloc` result whose address is both one past the end of `b₁` and
the start of `b₂`); every operand's value comes from the frame's slots.

* `asg154_freed`: `ph = (set*)canong + m*(size_t)samerows` alone (the comma's right operand) at
  `samerows = 0` with `b₁` freed (`reach_vcg_assignAmbUp` at the offset 0): `ph` holds the start
  of `b₂`.
* `init154_zero`: the for-init with `samerows = 0`, both blocks alive (`reach_vcg_asgIntPtrAmb`
  at the offset 0): `ph` holds the ambiguity itself and its class stays uncommitted.
* `init154_pos`: the for-init with `samerows = z > 0` and `m > 0` (`reach_vcg_asgIntPtrAmb` at
  the offset `8 m z`): `i` holds `z`, `ph` holds `.blk b₂ (8 m z) .whole`, and the class is
  committed to `b₂`.
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbAsgEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG
  LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.IncLvEx VerifiedCC.Logic.VCG.Examples.IncLAmb

/-- naugraph.c. -/
abbrev ngP : Program := TrackerTheorems.NautyCanon.naugraph

/-- A position in naugraph.c. -/
abbrev ng (l c o : Nat) : SrcPos := { file := "cache/nauty/unpacked/nauty2_9_3/naugraph.c", line := l, col := c, offset := o }

/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `size_t`, `unsigned long` under its typedef name. -/
abbrev tSz : QualType := .mk (.int .ulong) {} (some "size_t")

/-- `(set*)canong`. -/
abbrev pa154 : Ast.Expr :=
  .mk (.conv .cast (.mk (.conv .lvalue (.mk (.var (.local "canong")) tPG .lvalue (ng 154 37 2443)) false false [])
    tPG .rvalue (ng 154 37 2443)) true false []) tPSet .rvalue (ng 154 37 2443)

/-- `m*(size_t)samerows`, in `size_t` arithmetic. -/
abbrev i154 : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64)
    (.mk (.conv .usualArith (rdV "m" (ng 154 48 2454) (ng 154 48 2454)) false false []) tUL .rvalue (ng 154 48 2454))
    (.mk (.conv .cast (rdV "samerows" (ng 154 60 2466) (ng 154 60 2466)) true false []) tSz .rvalue (ng 154 60 2466))
    false) tUL .rvalue (ng 154 50 2456)

/-- `ph = (set*)canong + m*(size_t)samerows`, the comma's right operand. -/
abbrev asg154 : Ast.Expr :=
  .mk (.assign (.mk (.var (.local "ph")) tPSet .lvalue (ng 154 24 2430)) (upR pa154 i154 8 tPSet .rvalue (ng 154 45 2451)))
    tPSet .rvalue (ng 154 27 2433)

/-- `i = samerows, ph = (set*)canong + m*(size_t)samerows`: updatecan's for-init at naugraph.c:154. -/
abbrev init154 : Ast.Expr :=
  .mk (.comma (.mk (.assign (.mk (.var (.local "i")) tI .lvalue (ng 154 10 2416)) (rdV "samerows" (ng 154 14 2420) (ng 154 14 2420)))
      tI .rvalue (ng 154 12 2418)) asg154) tPSet .rvalue (ng 154 22 2428)

set_option maxRecDepth 200000 in
/-- **`stmtsAt` collects `init154` at naugraph.c:154**: the expression statements and condition-line
`for` loops `stmtsAt` selects at that line of updatecan are exactly `.expr init154`. Its place as
the `for`'s first clause is `loop154_eq`'s. -/
theorem stmts154 : AmbUpEx.stmtsAt ngP "updatecan" 154 = [.expr init154] := by rfl

/-- updatecan's sixth top-level statement in the frontend's tree: the second `for` loop's own block
(the frontend's form of a `for` with a first clause, the clause then the loop). -/
def updatecanLoop : Option Stmt :=
  match defBody? ngP "updatecan" with
  | some b => match b.body with
    | .block _ ss => ss[5]?
    | _ => none
  | none => none

set_option maxRecDepth 200000 in
/-- **`init154` is the first clause of the `for` at naugraph.c:154–155**: the loop's own block
holds exactly `init154` as an expression statement, then the `for` whose condition is on line
155 and whose step is `++i, ph += m` (`step155`), its first clause an expression (`.expr`). So
`init154` runs once, before the loop's first test. -/
theorem loop154_eq : ∃ (c : Ast.Expr) (body : Stmt) (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos),
    updatecanLoop = some (.block #[] #[.expr init154, .for (some c) (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body .expr]) ∧
      c.loc.line = 155 :=
  ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩

/-! ### The operands' values -/

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- `(set*)canong` reads `canong`'s pointer. -/
theorem pv_pa154 (hF : FrB heap L m₀ A S M) {sc : Slot} (hlc : look S "canong" = some sc) (hlayc : sc.lay = .ptr)
    {q : Ptr} (hvc : sc.v = .ptr q) (hloc : LayOK L A tPG .ptr) : ptrVal ⟨L, A⟩ M pa154 = some q := by
  have h := hF.ptrVal hlc hlayc hvc hloc (l₁ := ng 154 37 2443) (l₂ := ng 154 37 2443) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := tPG)
  simp only [ptrVal] at h ⊢
  simp [h]
  rfl

/-- `m*(size_t)samerows` is the product, for `m` and `samerows` at least 0. -/
theorem pv_i154 (hT : L.target = .x86_64_linux) (hF : FrB heap L m₀ A S M) {sm ss : Slot}
    (hlm : look S "m" = some sm) (hlaym : sm.lay = .int 4 true 4) {mv : Int} (hvm : sm.v = .int mv)
    (hls : look S "samerows" = some ss) (hlays : ss.lay = .int 4 true 4) {z : Int} (hvs : ss.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) (hm0 : 0 ≤ mv) (hm1 : mv < 2 ^ 31) (hz0 : 0 ≤ z) (hz1 : z < 2 ^ 31) :
    pureVal ⟨L, A⟩ M i154 = some (mv * z) := by
  have hm := hF.pureVal hlm hlaym hvm hlo (l₁ := ng 154 48 2454) (l₂ := ng 154 48 2454) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := tI)
  have hs := hF.pureVal hls hlays hvs hlo (l₁ := ng 154 60 2466) (l₂ := ng 154 60 2466) (f₁ := false) (f₂ := false)
    (rp := []) (c := .rvalue) (t' := tI)
  have hw : Target.x86_64_linux.intWidth .ulong = 64 := by decide
  have hcm : convInt Target.x86_64_linux .ulong mv = mv :=
    convInt_unsigned (by decide) (by decide) hm0 (by rw [hw]; omega)
  have hcz : convInt Target.x86_64_linux .ulong z = z :=
    convInt_unsigned (by decide) (by decide) hz0 (by rw [hw]; omega)
  have hp : mv * z < 2 ^ 64 := by
    have h₁ : mv * z ≤ mv * (2 ^ 31) := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hz1) hm0
    have h₂ : mv * (2 ^ 31) ≤ (2 ^ 31) * (2 ^ 31) := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hm1) (by decide)
    have : ((2 : Int) ^ 31) * 2 ^ 31 < 2 ^ 64 := by decide
    omega
  simp only [pureVal] at hm hs ⊢
  simp only [hm, hs, hT]
  show intArith .mul false 64 (convInt Target.x86_64_linux .ulong mv) (convInt Target.x86_64_linux .ulong z) = _
  rw [hcm, hcz, intArith_mul_unsigned]
  exact congrArg some (Int.emod_eq_of_lt (Int.mul_nonneg hm0 hz0) hp)

end

/-! ### The assignments -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`ph = (set*)canong + m*(size_t)samerows` with `samerows = 0` and `canong`'s lower block
freed**: `ph` holds the start of `b₂` after it, every block below `M.next` other than `ph`'s slot
is as in `M`, and every choice is as it was. -/
theorem asg154_freed (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {sp : Slot} (hlp : look S "ph" = some sp) (hlayp : sp.lay = .ptr) (hlop : LayOK L A tPSet .ptr)
    {sc : Slot} (hlc : look S "canong" = some sc) (hlayc : sc.lay = .ptr) {b₁ b₂ : BlockId} {j : Nat}
    (hvc : sc.v = .ptr (.amb b₁ b₂ j .whole)) (hloc : LayOK L A tPG .ptr) (hj : M.choiceOf j = none)
    {sm : Slot} (hlm : look S "m" = some sm) (hlaym : sm.lay = .int 4 true 4) {mv : Int} (hvm : sm.v = .int mv)
    (hm0 : 0 ≤ mv) (hm1 : mv < 2 ^ 31)
    {ss : Slot} (hls : look S "samerows" = some ss) (hlays : ss.lay = .int 4 true 4) (hvs : ss.v = .int 0)
    (hlo : LayOK L A tI (.int 4 true 4))
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hd : M.aliveB b₁ = false) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr asg154) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S "ph" (.ptr (.blk b₂ 0 .whole))) M' → KeptOut [sp.b] M M' →
      (∀ j', M'.choiceOf j' = M.choiceOf j') →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr asg154) k A stk M, log) := by
  have hn : M.norm (.amb b₁ b₂ j .whole) = .blk b₂ 0 .whole := by
    have h₂ : M.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
    simp [Mem.norm, hj, hd, h₂]
  have hy : pureVal ⟨L, A⟩ M i154 = some 0 := by
    simpa using pv_i154 hT hF hlm hlaym hvm hls hlays hvs hlo hm0 hm1 (Int.le_refl 0) (by decide)
  have hz : (0 : Int) * (8 : Nat) = 0 := by decide
  exact reach_vcg_assignAmbUp (y := 0) (sz := 8) hIK hF hlp hlayp hlop (pv_pa154 hF hlc hlayc hvc hloc) hj hy hb
    hal hob (by decide) (by omega) (fun _ => rfl) hK hI fun M' hF' hko _ hc hI' => by
      rw [ambUpMem_zero hz, ambUpPtr_zero hz, hn] at hF'
      rw [ambUpMem_zero hz] at hko hc
      exact h M' hF' hko hc hI'

/-- **updatecan's for-init with `samerows = 0`**, both of `canong`'s blocks alive: `i` holds 0
and `ph` holds the ambiguity itself after it, its class stays uncommitted (every choice as it
was), and every block below `M.next` other than the two slots is as in `M`. -/
theorem init154_zero (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {s : Slot} (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {sp : Slot} (hlp : look S "ph" = some sp) (hlayp : sp.lay = .ptr) (hlop : LayOK L A tPSet .ptr)
    {sc : Slot} (hlc : look S "canong" = some sc) (hlayc : sc.lay = .ptr) {b₁ b₂ : BlockId} {j : Nat}
    (hvc : sc.v = .ptr (.amb b₁ b₂ j .whole)) (hloc : LayOK L A tPG .ptr) (hj : M.choiceOf j = none)
    {sm : Slot} (hlm : look S "m" = some sm) (hlaym : sm.lay = .int 4 true 4) {mv : Int} (hvm : sm.v = .int mv)
    (hm0 : 0 ≤ mv) (hm1 : mv < 2 ^ 31)
    {ss : Slot} (hls : look S "samerows" = some ss) (hlays : ss.lay = .int 4 true 4) (hvs : ss.v = .int 0)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) (h₁ : M.aliveB b₁ = true) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr init154) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S "i" (.int 0)) "ph" (.ptr (.amb b₁ b₂ j .whole))) M' →
      KeptOut [s.b, sp.b] M M' → M'.choiceOf j = none → (∀ j', M'.choiceOf j' = M.choiceOf j') →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr init154) k A stk M, log) := by
  have hn : M.norm (.amb b₁ b₂ j .whole) = .amb b₁ b₂ j .whole := by
    have h₂ : M.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
    simp [Mem.norm, hj, h₁, h₂]
  have hz : (0 : Int) * (8 : Nat) = 0 := by decide
  exact reach_vcg_asgIntPtrAmb (y := 0) (sz := 8) (v' := 0) hIK hF hl hlay hlo (hF.pureVal hls hlays hvs hlo) (by decide)
    (look_upd_ne (by decide) hlp) hlayp hlop
    (fun _ hF₁ _ => pv_pa154 hF₁ (look_upd_ne (by decide) hlc) hlayc hvc hloc) hj
    (fun _ hF₁ _ => by
      simpa using pv_i154 hT hF₁ (look_upd_ne (by decide) hlm) hlaym hvm (look_upd_ne (by decide) hls) hlays hvs
        hlo hm0 hm1 (Int.le_refl 0) (by decide))
    hb hne hal hob (by decide) (by omega) (fun _ => rfl) hK hI fun M' hF' hko _ hc hI' => by
      rw [ambUpMem_zero hz, ambUpPtr_zero hz, hn] at hF'
      rw [ambUpMem_zero hz] at hko hc
      exact h M' hF' hko (by rw [hc]; exact hj) hc hI'

/-- **updatecan's for-init with `samerows = z > 0` and `m > 0`**: `i` holds `z` (wrapped, `v'`)
and `ph` holds `.blk b₂ (8 m z) .whole` after it, over the frame after the commit; every block
below `M.next` other than the two slots is as in the committed memory; `canong`'s class is
committed to `b₂`. -/
theorem init154_pos (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {s : Slot} (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {sp : Slot} (hlp : look S "ph" = some sp) (hlayp : sp.lay = .ptr) (hlop : LayOK L A tPSet .ptr)
    {sc : Slot} (hlc : look S "canong" = some sc) (hlayc : sc.lay = .ptr) {b₁ b₂ : BlockId} {j : Nat}
    (hvc : sc.v = .ptr (.amb b₁ b₂ j .whole)) (hloc : LayOK L A tPG .ptr) (hj : M.choiceOf j = none)
    {sm : Slot} (hlm : look S "m" = some sm) (hlaym : sm.lay = .int 4 true 4) {mv : Int} (hvm : sm.v = .int mv)
    (hm0 : 0 < mv) (hm1 : mv < 2 ^ 31)
    {ss : Slot} (hls : look S "samerows" = some ss) (hlays : ss.lay = .int 4 true 4) {z : Int}
    (hvs : ss.v = .int z) (hz0 : 0 < z) (hz1 : z < 2 ^ 31) {v' : Int} (hw : wrapInt true 4 z = v')
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hks : mv * z * 8 ≤ blk.size) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr init154) k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j .whole) true) A
        (upd (upd S "i" (.int v')) "ph" (.ptr (.blk b₂ (mv * z * 8).toNat .whole))) M' →
      KeptOut [s.b, sp.b] (M.commit (.amb b₁ b₂ j .whole) true) M' →
      (∀ b, K b → b < (m₀.commit (.amb b₁ b₂ j .whole) true).next) → M'.choiceOf j = some true →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr init154) k A stk M, log) := by
  have hp : 0 < mv * z * ((8 : Nat) : Int) := Int.mul_pos (Int.mul_pos hm0 hz0) (by decide)
  exact reach_vcg_asgIntPtrAmb (y := mv * z) (sz := 8) hIK hF hl hlay hlo (hF.pureVal hls hlays hvs hlo) hw
    (look_upd_ne (by decide) hlp) hlayp hlop
    (fun _ hF₁ _ => pv_pa154 hF₁ (look_upd_ne (by decide) hlc) hlayc hvc hloc) hj
    (fun _ hF₁ _ => pv_i154 hT hF₁ (look_upd_ne (by decide) hlm) hlaym hvm (look_upd_ne (by decide) hls) hlays hvs
        hlo (Int.le_of_lt hm0) hm1 (Int.le_of_lt hz0) hz1)
    hb hne hal hob (Int.le_of_lt hp) (by push_cast; omega) (fun e => absurd e (Int.ne_of_gt hp)) hK hI
    fun M' hF' hko hK' hc hI' => by
      rw [ambUpMem_pos hp, ambUpPtr_pos hp] at hF'
      rw [ambUpMem_pos hp] at hko hK' hc
      exact h M' (by simpa using hF') hko hK' ((hc j).trans (PtrTo.choiceOf_commit_self hj)) hI'

end

end VerifiedCC.Logic.VCG.Examples.AmbAsgEx
