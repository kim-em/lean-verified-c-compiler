/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.RdAsgCmp

/-!
`reach_vcg_iteRdAsgCmp` at naugraph.c:269 (and :280),
`if ((x = ((*set1++) & (*set2++))) != 0)`: `set1`, `set2` `set *`
locals pointing into the caller's arrays (`workset` and a row of `g`),
`x` a `setword` local. The tree is the frontend's for that test (lean-cc's
AST record of naugraph.c: the post-increments of element size 8, the
reads converted from lvalues, the `unsigned long` `&`, the comparison
with `0` converted by the usual arithmetic conversions); the cells read,
the increments and the side facts are hypotheses. The point is that the
rule's conclusion matches the frontend's tree, both pointers move one
word on, and the branch taken is the `then` branch exactly when the word
stored in `x` is nonzero.
-/

namespace VerifiedCC.Logic.VCG.Examples.RdAsgCmpEx

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `set` (`unsigned long`, as written). -/
abbrev tSet : QualType := .mk (.int .ulong) {} (some "set")

/-- `*p++`, read, `p` a `set *` local. -/
abbrev rdInc (p : String) (tP : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrIncDec false true (.mk (.var (.local p)) tP .lvalue l) 8) tP .rvalue l)
    false) tSet .lvalue l) false false []) tSet .rvalue l

/-- `0`, converted to `unsigned long`. -/
abbrev zero (l : SrcPos) : Ast.Expr := .mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue l) false false []) tUL .rvalue l

/-- `(x = ((*set1++) & (*set2++))) != 0`. -/
abbrev cond (tP tX : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64) (.mk (.assign (.mk (.var (.local "x")) tX .lvalue l)
      (.mk (.arith .bitAnd (.unsigned 64) (rdInc "set1" tP l) (rdInc "set2" tP l) false) tUL .rvalue l)) tUL .rvalue l)
    (zero l) false) tI .rvalue l

/-- The read `*p++` of the word at `off` of block `bo`, `p` at slot `s`. -/
abbrev rd (p : String) (tP : QualType) (l : SrcPos) (s : Slot) (bo off : Nat) (c : Int) : PRd where
  lv := .mk (.var (.local p)) tP .lvalue l
  pre := false
  inc := true
  sz := 8
  tyI := tP
  catI := .rvalue
  locI := l
  sb := false
  tL := tSet
  lL := l
  cst := false
  fe := false
  rp := []
  tC := tSet
  catC := .rvalue
  lC := l
  bx := s.b
  al := 8
  q := .blk bo off .whole
  q' := .blk bo (off + 8) .whole
  bo := bo
  off := off
  n := 8
  sg := false
  alR := 8
  c := c

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
    {l : SrcPos} {tP tX : QualType} (hF : Fr L m₀ A Sc M) {s₁ s₂ sx : Slot}
    (hl₁ : look Sc "set1" = some s₁) (hl₂ : look Sc "set2" = some s₂) (hlx : look Sc "x" = some sx)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) (hlayx : sx.lay = .int 8 false 8)
    (hlo₁ : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false) (hlox : LayOK L A tX (.int 8 false 8))
    {b₁ o₁ b₂ o₂ : Nat} (hv₁ : s₁.v = .ptr (.blk b₁ o₁ .whole)) (hv₂ : s₂.v = .ptr (.blk b₂ o₂ .whole))
    (hb₁ : b₁ < m₀.next) (hb₂ : b₂ < m₀.next) {c₁ c₂ : Int}
    (hc₁ : cellValAt M b₁ o₁ 8 false 8 = some c₁) (hc₂ : cellValAt M b₂ o₂ 8 false 8 = some c₂)
    (hadd₁ : addPtr M (.blk b₁ o₁ .whole) (incBy true 8) = some (.blk b₁ (o₁ + 8) .whole))
    (hadd₂ : addPtr M (.blk b₂ o₂ .whole) (incBy true 8) = some (.blk b₂ (o₂ + 8) .whole))
    (hvf₁ : volFree ⟨L, A⟩ (rd "set1" tP l s₁ b₁ o₁ c₁).Lx = true)
    (hvf₂ : volFree ⟨L, A⟩ (rd "set2" tP l s₂ b₂ o₂ c₂).Lx = true)
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    {v : Int} (har : intArith .bitAnd false 64 c₁ c₂ = some v) (hwv : wrapInt false 8 v = v)
    (hR : pureVal ⟨L, A⟩ M (zero l) = some 0) (hag : ∀ M' e₀, Sub e₀ (zero l) → ValsAgree ⟨L, A⟩ M' M e₀)
    (hav₁ : LoadsAvoid ⟨L, A⟩ M s₁.b (zero l)) (hav₂ : LoadsAvoid ⟨L, A⟩ M s₂.b (zero l))
    (havx : LoadsAvoid ⟨L, A⟩ M sx.b (zero l)) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd (upd (upd Sc "set1" (.ptr (.blk b₁ (o₁ + 8) .whole))) "set2"
        (.ptr (.blk b₂ (o₂ + 8) .whole))) "x" (.int v)) M' →
      I (.stmt (if v ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond tP tX l) tS eS) k A stk M, log) := by
  let R₁ := rd "set1" tP l s₁ b₁ o₁ c₁
  let R₂ := rd "set2" tP l s₂ b₂ o₂ c₂
  have g₁ := hF.slot_ge (lookL_mem hl₁).1
  have g₂ := hF.slot_ge (lookL_mem hl₂).1
  have hok : ∀ {x : String} {s : Slot} {b o : Nat} {c : Int}, look Sc x = some s → b < m₀.next →
      volFree ⟨L, A⟩ (rd x tP l s b o c).Lx = true → (rd x tP l s b o c).OK L A := by
    intro x s b o c hl hb hvf
    have g := hF.slot_ge (lookL_mem hl).1
    exact {
      var := hF.prdVar hl hlo₁ hvt l
      tgt := rfl
      ne := show b ≠ s.b by bomega
      vol := hvf
      tvol := rfl
      tint := ⟨_, rfl⟩
      acc := hacc }
  let J : RAC := {
    S₁ := R₁, S₂ := R₂, ob := .bitAnd, kb := .unsigned 64, feB := false, tyB := tUL
    catB := .rvalue, locB := l, lhs := .mk (.var (.local "x")) tX .lvalue l, tyA := tUL, catA := .rvalue
    locA := l, o := .ne, kc := .unsigned 64, R := zero l, ty := tI, cat := .rvalue, loc := l
    bx := sx.b, nx := 8, sx := false, alx := 8, v := v, y := 0
    fe' := false }
  have e₁ : (cmpRes .ne v 0 ≠ 0) = (v ≠ 0) := by
    by_cases hz : v = 0 <;> simp [cmpRes, cmpNum, hz]
  refine reach_vcg_iteRdAsgCmp (S := J) hIK hF hl₁ hl₂ hlx (by decide) (by decide) (by decide) hlay₁ hlay₂ hlayx
    hlox rfl rfl rfl rfl rfl (hok hl₁ hb₁ hvf₁) (hok hl₂ hb₂ hvf₂) rfl rfl rfl rfl hv₁ hv₂ hc₁ hc₂ hadd₁ hadd₂
    hb₁ hb₂ ⟨false, 64, rfl, har⟩ rfl hR hag hav₁ hav₂ havx hK hI fun M' hF' hI' => ?_
  simp only [J, e₁, hwv] at hI' hF' ⊢
  exact h M' hF' hI'

end VerifiedCC.Logic.VCG.Examples.RdAsgCmpEx
