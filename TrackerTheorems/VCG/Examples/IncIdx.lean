/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.IncIdx
import TrackerTheorems.VCG.ReachIncIdx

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
    (hF : Fr L m₀ A Sc M) {s : Slot} (hl : look Sc "i" = some s) (hlay : s.lay = .int 4 true 4)
    {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) {r : Int}
    (har : intArith .add true 32 (convInt L.target .int z) 1 = some r)
    {bo : BlockId} {off : Nat}
    (hO : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p) false false []) tP .rvalue p)
      = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ (.mk (.conv .lvalue (.mk (.var (.local "ptn")) tP .lvalue p) false false []) tP .rvalue p) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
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
      ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .lvalue (.mk (.var (.local "level")) tI .lvalue p) false false [])
      tI .rvalue p))
    (ht : cmpRes .gt (f (incVal L.target true .int z r).toNat) y ≠ 0 → ∀ M',
      Fr L m₀ A (upd Sc "i" (.int (wrapInt true 4 (convInt L.target .int r)))) M' →
      Exec L E log Q (.stmt (.block #[] #[]) (.loopWhile (cheapCond p tP) (.block #[] #[]) kk) A stk M'))
    (hf : cmpRes .gt (f (incVal L.target true .int z r).toNat) y = 0 → ∀ M',
      Fr L m₀ A (upd Sc "i" (.int (wrapInt true 4 (convInt L.target .int r)))) M' →
      Exec L E log Q (.stmt .null kk A stk M')) :
    Exec L E log Q (.stmt (.while (cheapCond p tP) (.block #[] #[])) kk A stk M) :=
  vcg_whileIdx (pre := true) (inc := true) (kd := .signed 32) (ct := tI) (O := .mk (.conv .lvalue
    (.mk (.var (.local "ptn")) tP .lvalue p) false false []) tP .rvalue p) hF hl hlay hv hlo rfl rfl rfl har hO hagO havO hAr hne h0 hlt rfl rfl hacc hvol rfl
    (by decide) hR hag hav rfl ht hf

/-! ### Through a heap pointer that may be ambiguous

`reach_vcg_whileIdxH` and `reach_vcg_iteIdxH` at the shapes of cheapautom's
`while (ptn[++i] > level) {}` and fmptn's `if (lab[++i] < lmin)`
(nautil.c:442), `ptn` and `lab` pointer locals. In the first, `ptn` holds
the ambiguous pointer `.amb b₁ bo j` of two adjacent `malloc`'d blocks with
no choice made for its class (`PtrTo`'s second case, offset 0), so the
access at the positive index `++i` is its first and commits the class;
the loop goes on in a memory with some choices, the entry memory given the
same ones. In the second, `lab` holds a block pointer, and the index may be
0. -/

section Heap

open VerifiedCC.Sem VerifiedCC.C.Mem TrackerTheorems.Run

/-- `int *`. -/
abbrev tPI : QualType := .mk (.pointer tI) {} none

/-- `x` read, `x` an `int *` or `int` local. -/
abbrev rd (x : String) (t : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue p) false false []) t .rvalue p

/-- `P[++i] o R`, with the frontend's node shape. -/
abbrev idxCond (o : CmpOp) (P R : String) (p : SrcPos) : Ast.Expr :=
  .mk (.cmp o (.signed 32)
    (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd P tPI p)
      (.mk (.incDec true true (.mk (.var (.local "i")) tI .lvalue p) (.signed 32) tI false) tI .rvalue p) 4 false)
      tPI .rvalue p) true) tI .lvalue p) false false []) tI .rvalue p)
    (rd R tI p) false) tI .rvalue p

/-- **cheapautom's loop test, `ptn` uncommitted at the access.** -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont}
    {stk : List Frame} {p : SrcPos} (hF : FrB heap L m₀ A Sc M) {s sp : Slot} (hl : look Sc "i" = some s)
    (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) {r : Int}
    (har : intArith .add true 32 (convInt L.target .int z) 1 = some r)
    (hlp : look Sc "ptn" = some sp) (hloP : LayOK L A tPI .ptr) {b₁ bo : BlockId} {j : Nat}
    (hcell : ptrCellAt M sp.b 0 8 = some (.amb b₁ bo j .whole)) (hb₁ : b₁ ≠ bo) (hch : M.choiceOf j = none)
    (hagO : ∀ e₀, Sub e₀ (rd "ptn" tPI p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b (rd "ptn" tPI p))
    {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo 0 4 true len f) (hne : bo ≠ s.b)
    (hpos : 0 < incVal L.target true .int z r) (hlt : incVal L.target true .int z r < len)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (rd "ptn" tPI p)
      (.mk (.incDec true true (.mk (.var (.local "i")) tI .lvalue p) (.signed 32) tI false) tI .rvalue p) 4 false)
      tPI .rvalue p) true) tI .lvalue p) = true)
    {y : Int} (hR : pureVal ⟨L, A⟩ M (rd "level" tI p) = some y)
    (hag : ∀ e₀, Sub e₀ (rd "level" tI p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b (rd "level" tI p)) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.while (idxCond .gt "ptn" "level" p) (.block #[] #[])) kk A stk M, log))
    (ht : cmpRes .gt (f (incVal L.target true .int z r).toNat) y ≠ 0 → ∀ m₀' M',
      FrB heap L m₀' A (upd Sc "i" (.int (wrapInt true 4 (convInt L.target .int r)))) M' →
      (∃ g, M' = { storeMem M s.b 4 (convInt L.target .int r) with ambChoice := g } ∧
        m₀' = { m₀ with ambChoice := g } ∧ ∀ i v, m₀.ambChoice i = some v → g i = some v) →
      I (.stmt (.block #[] #[]) (.loopWhile (idxCond .gt "ptn" "level" p) (.block #[] #[]) kk) A stk M', log) →
      Reach (openLTS L E) I W Q
        (.stmt (.block #[] #[]) (.loopWhile (idxCond .gt "ptn" "level" p) (.block #[] #[]) kk) A stk M', log))
    (hf : cmpRes .gt (f (incVal L.target true .int z r).toNat) y = 0 → ∀ m₀' M',
      FrB heap L m₀' A (upd Sc "i" (.int (wrapInt true 4 (convInt L.target .int r)))) M' →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (idxCond .gt "ptn" "level" p) (.block #[] #[])) kk A stk M, log) :=
  reach_vcg_whileIdxH (pre := true) (inc := true) (kd := .signed 32) (ct := tI) hIK hF hl hlay hv hlo rfl rfl rfl
    har (hF.ptrVal_at hlp hloP hcell) (.inr ⟨rfl, b₁, j, hb₁, rfl, hch⟩) hagO havO ChoiceBlind.varRd hAr hne
    (Int.le_of_lt hpos) hlt (.inl hpos) rfl rfl hacc hvol rfl (by decide) hR hag hav ChoiceBlind.varRd rfl hK hI
    (fun hc m₀' M' hF' _ hg hI' => ht hc m₀' M' hF' hg hI') (fun hc m₀' M' hF' _ _ hI' => hf hc m₀' M' hF' hI')

/-- **fmptn's inner test**, `lab` a block pointer, at any index from 0. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont}
    {stk : List Frame} {p : SrcPos} (hF : FrB heap L m₀ A Sc M) {s sp : Slot} (hl : look Sc "i" = some s)
    (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) {r : Int}
    (har : intArith .add true 32 (convInt L.target .int z) 1 = some r)
    (hlp : look Sc "lab" = some sp) (hloP : LayOK L A tPI .ptr) {bo : BlockId} {off : Nat}
    (hcell : ptrCellAt M sp.b 0 8 = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ (rd "lab" tPI p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b (rd "lab" tPI p))
    {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off 4 true len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target true .int z r) (hlt : incVal L.target true .int z r < len)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (rd "lab" tPI p)
      (.mk (.incDec true true (.mk (.var (.local "i")) tI .lvalue p) (.signed 32) tI false) tI .rvalue p) 4 false)
      tPI .rvalue p) true) tI .lvalue p) = true)
    {y : Int} (hR : pureVal ⟨L, A⟩ M (rd "lmin" tI p) = some y)
    (hag : ∀ e₀, Sub e₀ (rd "lmin" tI p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b (rd "lmin" tI p)) (hK : ∀ b, K b → b < m₀.next) {tb eb : Stmt}
    (hI : I (.stmt (.ite (idxCond .lt "lab" "lmin" p) tb eb) kk A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A (upd Sc "i" (.int (wrapInt true 4 (convInt L.target .int r)))) M' →
      I (.stmt (if f (incVal L.target true .int z r).toNat < y then tb else eb) kk A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if f (incVal L.target true .int z r).toNat < y then tb else eb) kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (idxCond .lt "lab" "lmin" p) tb eb) kk A stk M, log) :=
  reach_vcg_iteIdxH (pre := true) (inc := true) (kd := .signed 32) (ct := tI) hIK hF hl hlay hv hlo rfl rfl rfl
    har (hF.ptrVal_at hlp hloP hcell) (.blk bo off) hagO havO ChoiceBlind.varRd hAr hne h0 hlt (.inr rfl) rfl rfl
    hacc hvol rfl (by decide) hR hag hav ChoiceBlind.varRd rfl hK hI fun m₀' M' hF' _ _ hI' => by
      have e : (if cmpRes .lt (f (incVal L.target true .int z r).toNat) y ≠ 0 then tb else eb) =
          if f (incVal L.target true .int z r).toNat < y then tb else eb := by
        by_cases hc : f (incVal L.target true .int z r).toNat < y <;> simp [cmpRes, cmpNum, hc]
      rw [e] at hI' ⊢
      exact h m₀' M' hF' hI'

end Heap

end VerifiedCC.Logic.VCG.Examples
