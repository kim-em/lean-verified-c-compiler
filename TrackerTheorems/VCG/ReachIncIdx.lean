/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachEngines
import TrackerTheorems.VCG.IncIdx

/-!
# Reach statement rules: `while (O[++x] op R)`

The twins of PR1b's `exec_cmpIdx`, `exec_whileIdx` and `vcg_whileIdx`
(`TrackerTheorems/VCG/IncIdx.lean`; cheapautom's `while (ptn[++i] > level)`):
the evaluation passes through `XC`, whose memories are the start's and the
one with `x`'s store made (`IAS.InM`). The expression and statement rules
ask for `¬ K S.bx` (`x` may be any unprotected index, a global too); in
`reach_vcg_whileIdx` `x` is a frame slot, so not protected (`Fr.notK`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : IAS} {D : LdC} {C : IdxCmp} {c : Int} {n : Nat} {sg : Bool} {al : Nat} {kC kA : IntKind}

/-- **`*(O + I) op R` evaluates silently** to the comparison of the element
read with `R`'s value, `I`'s store made into a block not protected
(`exec_cmpIdx`). -/
theorem reach_cmpIdx (hIK : IKeep I K) (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA) (hC : C.OK L a m S)
    {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) (hK : ¬ K S.bx)
    (hI : I (.expr (.src (C.E S D)) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (C.z c)) fp) ec k a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (C.z c)) fp) ec k a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (C.E S D)) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (C.E S D)) ec k a stk m) rfl (XC L a m S D C c) (xcW S.O S.lv C.R)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r M h
    rcases h.inM with rfl | rfl
    · exact Kept.refl _
    · exact Kept.storeMem hK _ _
  · intro r M h hd; exact h.step_exists hS hD hC hd
  · intro r M h hd l st hs; exact h.stepS hS hD hC hc hd hs
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A `while` loop's test on `*(O + I) op R`**, split on its value; the
loop goes on with `I`'s store made (`exec_whileIdx`). -/
theorem reach_whileIdx (hIK : IKeep I K) (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) {body : Stmt} {kk : Cont} {stk : List Frame} (hK : ¬ K S.bx)
    (hI : I (.stmt (.while (C.E S D) body) kk a stk m, log))
    (ht : C.z c ≠ 0 → I (.stmt body (.loopWhile (C.E S D) body kk) a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (C.E S D) body kk) a stk (S.mS L.target m), log))
    (hf : C.z c = 0 → I (.stmt .null kk a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt .null kk a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (C.E S D) body) kk a stk m, log) := by
  refine Only.reachSame hIK only_whileS rfl rfl hI fun hI₀ =>
    reach_cmpIdx hIK hS hD hC notAsm_whileCond hK hI₀ fun fp hI₁ => ?_
  by_cases hx : C.z c = 0
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := C.z c) (fp := fp) (c := C.E S D) (body := body)
      (k := kk) (a := a) (stk := stk) (m := S.mS L.target m)
    rw [ite_eq_right (fun h => h hx)] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (hf hx)
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := C.z c) (fp := fp) (c := C.E S D) (body := body)
      (k := kk) (a := a) (stk := stk) (m := S.mS L.target m)
    rw [ite_eq_left hx] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (ht hx)

/-- **An `if`'s test on `*(O + I) op R`**: the branch its value picks,
with `I`'s store made. -/
theorem reach_iteIdx (hIK : IKeep I K) (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) {t e : Stmt} {kk : Cont} {stk : List Frame} (hK : ¬ K S.bx)
    (hI : I (.stmt (.ite (C.E S D) t e) kk a stk m, log))
    (hk : I (.stmt (if C.z c ≠ 0 then t else e) kk a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt (if C.z c ≠ 0 then t else e) kk a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (C.E S D) t e) kk a stk m, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpIdx hIK hS hD hC notAsm_ite hK hI₀ fun _ hI₁ => Only.reachSame hIK only_iteV rfl rfl hI₁ hk

end

/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame}

/-- **`while (O[I] op R) body`** for `I` a `++`/`--` of an integer slot `x`
(`vcg_whileIdxF`), `O`'s value fixed (`PtrFixed`), under `I`. -/
theorem reach_vcg_whileIdxF (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} {p : Ptr} (hO : ptrVal ⟨L, A⟩ M O = some p) (hfx : PtrFixed M p bo off)
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {body : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log))
    (ht : cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log))
    (hf : cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at ht hf
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hAr
  have hle : ne * k + ne ≤ ne * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl'
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hS : S.PtrOK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := ⟨p, hO, hfx⟩
      add := by
        show addPtr M _ ((if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * ne) = _
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk, show ((k : Int) * (ne : Int)) = ((ne * k : Nat) : Int) by
          push_cast; rw [Int.mul_comm]]
        exact addPtr_of_le (off := off) hb hal hobj (by omega)
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_whileIdx (S := S) (D := D) (C := C) hIK hS hD hC hnk hI (fun hz => ht hz _ hF') (fun hz => hf hz _ hF')

/-- **`if (O[I] op R) tb else eb`** for `I` a `++`/`--` of an integer slot
`x`, `O`'s value fixed (`PtrFixed`), under `I`: the branch taken, `x`
updated. -/
theorem reach_vcg_iteIdxF (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} {p : Ptr} (hO : ptrVal ⟨L, A⟩ M O = some p) (hfx : PtrFixed M p bo off)
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {tb eb : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log))
    (hbr : ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log) →
      Reach (openLTS L E) I W Q
        (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at hbr
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hAr
  have hle : ne * k + ne ≤ ne * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl'
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hS : S.PtrOK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := ⟨p, hO, hfx⟩
      add := by
        show addPtr M _ ((if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * ne) = _
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk, show ((k : Int) * (ne : Int)) = ((ne * k : Nat) : Int) by
          push_cast; rw [Int.mul_comm]]
        exact addPtr_of_le (off := off) hb hal hobj (by omega)
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_iteIdx (S := S) (D := D) (C := C) hIK hS hD hC hnk hI (hbr _ hF')

/-- **`while (O[I] op R) body`** for `I` a `++`/`--` of an integer slot `x`
(`vcg_whileIdx`), under `I`. -/
theorem reach_vcg_whileIdx (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} (hO : ptrVal ⟨L, A⟩ M O = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {body : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log))
    (ht : cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log))
    (hf : cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log) :=
  reach_vcg_whileIdxF hIK hF hl hlay hv hlo hkl hct hkd har hO (.blk _ _) hagO havO hAr hne h0 hlt htL htv hacc hvol htC hkc hR hag hav hw hK hI ht hf

end

attribute [c_enter_rule] reach_vcg_whileIdx

end VerifiedCC.Logic.VCG
