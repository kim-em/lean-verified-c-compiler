/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.IncIdx

/-! `vcg_whileIdx` at the shape of nauty's `while (ptn[++i] > level) {}`
(naugraph.c:512): `i`, `level` locals, `ptn` a pointer local. The side facts
are hypotheses; the point is that the rule's conclusion matches the
frontend's tree for that loop. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `int`, as the frontend writes it. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- `ptn[++i] > level`, with the frontend's node shape. -/
abbrev cheapCond (p : SrcPos) (tP : QualType) : Ast.Expr :=
  .mk (.cmp .gt (.signed 32)
    (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p)
        false false []) tP .rvalue p)
      (.mk (.incDec true true (.mk (.var (.local "i")) tI .lvalue p) (.signed 32) tI false) tI .rvalue p) 4 false)
      tP .rvalue p) true) tI .lvalue p) false false []) tI .rvalue p)
    (.mk (.conv .lvalue (.mk (.var (.local "level")) tI .lvalue p) false false []) tI .rvalue p) false)
    tI .rvalue p

example {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {m₀ : Mem} {A : Act}
    {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame} {p : SrcPos} {tP : QualType}
    (hF : Fr L m₀ A Sc M) {s : Slot} (hl : look Sc "i" = some s) (hlay : s.lay = .int 32 true 4)
    {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 32 true 4)) {r : Int}
    (har : intArith .add true 32 (convInt L.target .int z) 1 = some r)
    {bo : BlockId} {off : Nat}
    (hO : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p) false false []) tP .rvalue p)
      = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p) false false []) tP .rvalue p) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 32 (convInt L.target .int r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p) false false [])
      tP .rvalue p))
    {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off 4 true len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target true .int z r) (hlt : incVal L.target true .int z r < len)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p)
        false false []) tP .rvalue p)
      (.mk (.incDec true true (.mk (.var (.local "i")) tI .lvalue p) (.signed 32) tI false) tI .rvalue p) 4 false)
      tP .rvalue p) true) tI .lvalue p) = true)
    {y : Int}
    (hR : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "level")) tI .lvalue p) false false []) tI .rvalue p)
      = some y)
    (hag : ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "level")) tI .lvalue p) false false []) tI .rvalue p) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 32 (convInt L.target .int r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local "level")) tI .lvalue p) false false [])
      tI .rvalue p))
    (ht : cmpRes .gt (f (incVal L.target true .int z r).toNat) y ≠ 0 → ∀ M',
      Fr L m₀ A (upd Sc "i" (.int (wrapInt true 32 (convInt L.target .int r)))) M' →
      Exec L E log Q (.stmt (.block #[] #[]) (.loopWhile (cheapCond p tP) (.block #[] #[]) kk) A stk M'))
    (hf : cmpRes .gt (f (incVal L.target true .int z r).toNat) y = 0 → ∀ M',
      Fr L m₀ A (upd Sc "i" (.int (wrapInt true 32 (convInt L.target .int r)))) M' →
      Exec L E log Q (.stmt .null kk A stk M')) :
    Exec L E log Q (.stmt (.while (cheapCond p tP) (.block #[] #[])) kk A stk M) :=
  vcg_whileIdx (pre := true) (inc := true) (kd := .signed 32) (ct := tI) (O := .mk (.conv .lvalue
    (.mk (.var (.local "ptn")) tP .lvalue p) false false []) tP .rvalue p) hF hl hlay hv hlo rfl rfl rfl har hO hagO havO hAr hne h0 hlt rfl rfl hacc hvol rfl
    (by decide) hR hag hav rfl ht hf

end VerifiedCC.Logic.VCG.Examples
