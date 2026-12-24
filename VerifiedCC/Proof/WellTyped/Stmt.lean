/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Init
import VerifiedCC.Proof.WellTyped.Jumps

/-!
# `Typed` from `WellTyped`: statements

`Typed.stmt` of a well-typed statement of the slice (`StmtWT`, with
`Slice.checkStmt` and `Slice.compStmt` finding nothing) in a function
whose objects have distinct names and `Good` object types of the slice
with a size (`Objs`), and whose result type is of the slice or `void`.
The expressions are `res_expr`'s and `res_disc`'s, the initialisations
`initStep_of`'s, and the `case` labels of a `switch` are of its promoted
controlling type (`cases_of`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy checkExpr compExpr)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne foldl_empty)

/-- The objects of a function, and its result type `ret`, as the
statements of its body need them: distinct names, `Good` object types of
the slice with a size, and a result of the slice or `void`, or, with
`mr` (a definition `Slice.retMemDefOk` admits), a structure returned in
memory. -/
structure Objs (X : Typed.Ctx) (ret : QualType) (mr : Bool := false) : Prop where
  target : X.T = Target.x86_64_linux
  nodup : (X.vars.map (·.name)).Nodup
  good : ∀ v ∈ X.vars, Good X.P.composites X.P.enums v.type
  /-- An object type of the invariant at `true` (`ObjTyV`). -/
  obj : ∀ v ∈ X.vars, ObjTyV true v.type
  /-- The locals and parameters have no volatile part (the slice refuses
  volatile ones, `Slice.checkLocal`). -/
  nonvol : ∀ v ∈ X.vars, C.hasVolatile v.type = false
  size : ∀ v ∈ X.vars, (C.objSize X.T X.P.composites X.P.enums v.type.ty).isSome = true
  /-- With `mr`, a structure returned in memory (`C.retInMem`). -/
  mem : mr = true → C.retInMem X.T X.P.composites X.P.enums ret.ty = true ∧ ∃ c, ret.ty = .composite c
  /-- Otherwise a parameter type of the invariant at `true` (`ParP`: of
  `Lower.slicePG`, so possibly a pointer to volatile, or floating), or `void`. -/
  ret : mr = false → ParP ret ∨ isVoidTy ret = true

variable {X : Typed.Ctx} {ret : QualType} {mr : Bool}

theorem Setting.mod {Γ Γ' : Env} (hS : Setting Γ X) (h1 : Γ'.target = Γ.target) (h2 : Γ'.prog = Γ.prog)
    (h3 : Γ'.vars = Γ.vars) : Setting Γ' X :=
  ⟨h1.trans hS.target, h2.trans hS.prog, h3.trans hS.vars, hS.funSyms, hS.funChecked, hS.globalChecked, hS.strs, hS.noLinked⟩

theorem find_name {l : List LocalVar} (hnd : (l.map (·.name)).Nodup) {v : LocalVar} (hv : v ∈ l) :
    l.find? (·.name == v.name) = some v := by
  induction l with
  | nil => cases hv
  | cons d l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    by_cases hd : d.name = v.name
    · have : (d.name == v.name) = true := beq_iff_eq.2 hd
      rw [this]
      rcases List.mem_cons.1 hv with rfl | hv'
      · rfl
      · exact absurd (List.mem_map.2 ⟨v, hv', hd.symm⟩) hnd.1
    · have : (d.name == v.name) = false := by simpa using hd
      rw [this]
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl hd
      · exact ih hnd.2 hv'

theorem stepListRefs_mem : ∀ {l : List InitStep} {st : InitStep}, st ∈ l →
    ∀ s ∈ C.stepListRefs [st], s ∈ C.stepListRefs l
  | a :: l, st, h, s, hs => by
    rcases List.mem_cons.1 h with rfl | h
    · cases st <;> simp only [C.stepListRefs, List.append_nil, List.not_mem_nil] at hs ⊢ <;>
        simp [hs]
    · have := stepListRefs_mem h s hs
      cases a <;> simp [C.stepListRefs, this]

/-- `Typed`'s facts of a condition. -/
theorem cond_of {Γ : Env} (hS : Setting Γ X) {c : Expr} (hcd : CondExprOK Γ c) (hw : ExprWT Γ c)
    (hs : SOk X c) : (Typed.expr X c true false true && (Typed.isScalar c true || Typed.isFlt c)) = true := by
  obtain ⟨he, hv | ⟨-, hv⟩⟩ := (res_expr hS c hw hs).1 hcd.1
  · vo_simp [Bool.and_eq_true, Typed.isScalar, Typed.tyOf, Typed.isFlt, Typed.fltOf]
    exact ⟨he, isScalarF_of hv hcd.2⟩
  · -- A pointer to a volatile object (the decay of a volatile array).
    obtain ⟨τ, hτ⟩ := hv.sliceV
    simp [he, Typed.isScalar, Typed.tyOf, hτ]

theorem init_zero (hO : Objs X ret mr) {v : LocalVar} (hv : v ∈ X.vars) :
    Typed.initStep X v.type (.zero #[]) true false true = true := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hO.size v hv)
  have hsub : C.subobject X.T X.P.composites X.P.enums v.type (#[] : Array SubobjectStep).toList = some (0, v.type) := rfl
  vo_simp [Typed.initStep, hsub, Typed.fits, hn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨by omega, (hO.good v hv).1⟩

/-- A value type of the invariant at `true` is no structure or union. -/
theorem valTyV_notComp {q : QualType} (h : ValTyV true q) : ∀ c, q.ty ≠ .composite c := by
  intro c hc
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hc; subst hc
  rcases h with (h | h | h) | ⟨-, h | h⟩ <;>
    simp [Slice.isVoidTy, Slice.QualType.slice?, Slice.CType.slice?, Slice.QualType.flt?, VolPtrTy, Lower.volPtrG,
      FnPtrV, Slice.CType.isFnPtr, QualType.ty] at h

theorem ty_of_erase {q xt : QualType} {c : Nat} (h2 : xt.ty = .composite c)
    (hT : xt.erase = q.erase ∨ q.incompleteView.map QualType.erase = some xt.erase) : q.ty = .composite c := by
  obtain ⟨t, qs, w⟩ := q
  obtain ⟨xt', xq, xw⟩ := xt
  simp only [QualType.ty] at h2 ⊢; subst h2
  rcases hT with hT | hT
  · simp only [QualType.erase, QualType.mk.injEq, CType.erase] at hT
    exact erase_eq_comp hT.1.symm
  · cases t with
    | array e len => cases len <;> simp [QualType.incompleteView, QualType.erase, CType.erase] at hT
    | _ => simp [QualType.incompleteView] at hT

/-- `Typed.retMem` of the lvalue conversion of a local `x` of the
result's structure type, from its judgement (`ExprWT.varLocal`). -/
theorem retMem_var {Γ : Env} {v : LocalVar} {x : String} {xt t : QualType} {cx cat : ValueCat} {lx loc : SrcPos}
    {fc fe : Bool} {rp : List ConvKind} {c : Nat} (hS : Setting Γ X) (hO : Objs X ret mr)
    (hr : C.retInMem X.T X.P.composites X.P.enums ret.ty = true) (hc : ret.ty = .composite c)
    (h1 : t.ty = .composite c) (h2 : xt.ty = .composite c) (hxv : xt.quals.volatile = false)
    (hvm : v ∈ Γ.vars) (hvn : v.name = x)
    (hT : xt.erase = v.type.erase ∨ v.type.incompleteView.map QualType.erase = some xt.erase) :
    Typed.retMem X ret (.mk (.conv .lvalue (.mk (.var (.local x)) xt cx lx) fc fe rp) t cat loc) = true := by
  have hvt := ty_of_erase h2 hT
  have hv : v ∈ X.vars := hS.vars ▸ hvm
  have hvx : X.varTy x = some v.type := by
    subst hvn
    simp [Typed.Ctx.varTy, find_name hO.nodup hv]
  have hvv : v.type.quals.volatile = false := by
    have := hO.nonvol v hv
    cases hq : v.type with
    | mk t qs w =>
      rw [hq] at this
      unfold C.hasVolatile at this
      simp only [Bool.or_eq_false_iff] at this
      exact this.1
  rw [hc] at hr
  simp [Typed.retMem, hr, hvx, hvv, hvt, hc, h1, h2, hxv]

/-- **`return x;` of a structure returned in memory** (`Typed.retMem`):
the operand `Slice.retMemOperand` admits, of the result's type. -/
theorem retMem_of {Γ : Env} {e : Expr} (hS : Setting Γ X) (hO : Objs X ret mr) (hm : mr = true)
    (he : Slice.retMemOperand e = true) (hte : e.ty.ty.erase = ret.ty.nonAtomic.erase) (hw : ExprWT Γ e) :
    Typed.retMem X ret e = true := by
  obtain ⟨hr, c, hc⟩ := hO.mem hm
  unfold Slice.retMemOperand at he
  split at he
  · rename_i x xt cx lx fc fe rp t cat loc
    split at he
    · rename_i c₁ c₂ h1 h2
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he
      obtain ⟨rfl, hxv⟩ := he
      simp only [Expr.ty] at hte
      rw [h1, hc] at hte
      simp only [CType.erase, CType.nonAtomic] at hte
      cases hte
      cases hw with
      | conv _ _ _ _ _ hx =>
        cases hx with
        | varLocal _ _ _ hvm hvn hT =>
          exact retMem_var hS hO hr hc h1 h2 hxv hvm hvn hT
    · cases he
  · cases he


mutual
/-- **`Typed.stmt` of a well-typed statement of the slice.** -/
theorem stmt_of (hO : Objs X ret mr) : ∀ (s : Stmt) {Γ : Env} {loc loc' : SrcPos}, Setting Γ X → Γ.ret = ret →
    StmtWT Γ s → (Slice.checkStmt X.P.enums loc s true mr).rejections.isEmpty = true →
    (Slice.compStmt X.P.composites X.P.enums X.P.functions X.vars loc' s true).rejections.isEmpty = true →
    (∀ x ∈ C.stmtRefs s, x ∈ C.usedSyms X.P) → Typed.stmt X ret s true false true = true
  | .expr e, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    rw [Slice.checkStmt] at hc
    rw [Slice.compStmt] at hm
    rw [Typed.stmt]
    cases hw with
    | expr _ he =>
    split
    · next body hv =>
      split at hc
      · next body' hv' =>
        rw [hv] at hv'; cases hv'
        split at hm
        · next body'' hv'' =>
          rw [hv] at hv''; cases hv''
          simp only [rej_append, isEmpty_append] at hc
          obtain ⟨hok, hc⟩ := hc
          have hse : seStmtsOk body = true := by
            cases h : seStmtsOk body
            · simp [h, reject_ne] at hok
            · rfl
          obtain ⟨ss⟩ := body
          rw [Slice.checkStmts] at hc
          rw [Slice.compStmts] at hm
          rw [Typed.stmts, hse, Bool.true_and]
          exact stmtList_of hO ss (Γ := Γ.enterStmtExpr #[] ⟨ss⟩) (hS.mod rfl rfl rfl) hR (VerifiedCC.Proof.view_wt he hv)
            hc hm fun x h => hr x (by simpa [C.stmtRefs, C.stmtArrRefs, VerifiedCC.Proof.view_refs hv] using h)
        · next hn => rw [hv] at hn; cases hn
      · next hn => rw [hv] at hn; cases hn
    · next hv =>
      split at hc
      · next body hv' => rw [hv] at hv'; cases hv'
      · split at hm
        · next body hv' => rw [hv] at hv'; cases hv'
        · simp only [rej_append, isEmpty_append] at hc
          exact res_disc hS e he ⟨⟨_, hc.2⟩, hm, hr⟩ (discarded_rvalue hc.1)
  | .init x steps, _, loc, loc', hS, _, hw, hc, hm, hr => by
    cases hw
    case init v hv hn _ _ hst =>
      subst hn
      rw [hS.vars] at hv
      have hfind := find_name hO.nodup hv
      simp only [Slice.compStmt, hfind] at hm
      simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
      replace hc := hc.1.1
      rw [← Array.foldl_toList] at hm hc
      have hms := (foldl_empty (fun acc st => acc ++ Slice.compInitStep X.P.composites X.P.enums X.P.functions v.loc v.type st true)
        (fun st => (Slice.compInitStep X.P.composites X.P.enums X.P.functions v.loc v.type st true).rejections)
        (fun _ _ => rej_append _ _) _ _ hm).2
      have hcs := (foldl_empty (fun acc st => acc ++ Slice.checkInitStep X.P.enums loc st true)
        (fun st => (Slice.checkInitStep X.P.enums loc st true).rejections)
        (fun _ _ => rej_append _ _) _ _ hc).2
      vo_simp [Typed.stmt, Typed.Ctx.varTy, hfind, Option.map_some, List.all_eq_true]
      intro st hst'
      unfold C.initPre at hst'
      rcases List.mem_append.1 hst' with h | h
      · split at h
        · rw [List.mem_singleton] at h; subst h; exact init_zero hO hv
        · cases h
      · refine initStep_of hS hO.target (hO.good v hv) (by
          by_cases hsc : ScalV v.type
          · exact .inr hsc
          · exact .inl ((hO.obj v hv).strict (hO.nonvol v hv) hsc)) (hst st h) (hcs st h) (hms st h) ?_
        intro s hs
        have harr : C.stepArrRefs steps = C.stepListRefs steps.toList := by cases steps; rfl
        exact hr s (by simp only [C.stmtRefs, harr]; exact stepListRefs_mem h s hs)
  | .block xs ⟨ss⟩, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt, Slice.checkStmts] at hc
    simp only [Slice.compStmt, Slice.compStmts] at hm
    simp only [C.stmtRefs, C.stmtArrRefs] at hr
    cases hw with
    | block hb h =>
      vo_simp [Typed.stmt, Typed.stmts, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun x hx => ?_, (stmtList_of hO ss (Γ := Γ.enterBlock xs) (hS.mod rfl rfl rfl) hR h hc hm hr :)⟩
      obtain ⟨-, v, hv, hn, -⟩ := (hb.2 x hx)
      rw [hS.vars] at hv
      simp only [Typed.Ctx.varTy, Option.isSome_map, List.find?_isSome]
      exact ⟨v, hv, by simp [hn]⟩
  | .ite c t e, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Slice.compStmt, rej_append, isEmpty_append] at hm
    simp only [C.stmtRefs, List.mem_append] at hr
    cases hw with
    | ite hcd hc' ht he =>
      have := cond_of  hS hcd hc' ⟨⟨_, hc.1.1⟩, hm.1.1, fun s h => hr s (.inl (.inl h))⟩
      simp only [Bool.and_eq_true] at this
      vo_simp [Typed.stmt, Bool.and_eq_true]
      exact ⟨⟨this, (stmt_of hO t hS hR ht hc.1.2 hm.1.2 fun s h => hr s (.inl (.inr h)) :)⟩,
        (stmt_of hO e hS hR he hc.2 hm.2 fun s h => hr s (.inr h) :)⟩
  | .while c b, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Slice.compStmt, rej_append, isEmpty_append] at hm
    simp only [C.stmtRefs, List.mem_append] at hr
    cases hw with
    | «while» hcd hc' hb =>
      have := cond_of  hS hcd hc' ⟨⟨_, hc.1⟩, hm.1, fun s h => hr s (.inl h)⟩
      simp only [Bool.and_eq_true] at this
      vo_simp [Typed.stmt, Bool.and_eq_true]
      exact ⟨this, (stmt_of hO b (Γ := Γ.enterLoop) (hS.mod rfl rfl rfl) hR hb hc.2 hm.2 fun s h => hr s (.inr h) :)⟩
  | .doWhile b c, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Slice.compStmt, rej_append, isEmpty_append] at hm
    simp only [C.stmtRefs, List.mem_append] at hr
    cases hw with
    | doWhile hcd hc' hb =>
      have := cond_of  hS hcd hc' ⟨⟨_, hc.2⟩, hm.2, fun s h => hr s (.inr h)⟩
      simp only [Bool.and_eq_true] at this
      vo_simp [Typed.stmt, Bool.and_eq_true]
      exact ⟨this, (stmt_of hO b (Γ := Γ.enterLoop) (hS.mod rfl rfl rfl) hR hb hc.1 hm.1 fun s h => hr s (.inl h) :)⟩
  | .for c st b _, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    rw [Slice.checkStmt.eq_def] at hc
    simp only [rej_append, isEmpty_append] at hc
    rw [Slice.compStmt.eq_def] at hm
    simp only [rej_append, isEmpty_append] at hm
    simp only [C.stmtRefs, List.mem_append] at hr
    cases hw with
    | «for» hcd hc' hst hb =>
      rw [Typed.stmt.eq_def]
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, (stmt_of hO b (Γ := Γ.enterLoop) (hS.mod rfl rfl rfl) hR hb hc.2 hm.2 fun s h => hr s (.inr h) :)⟩
      · cases c with
        | none => rfl
        | some c =>
          have := cond_of  hS (hcd c rfl) (hc' c rfl)
            ⟨⟨_, hc.1.1⟩, hm.1.1, fun s h => hr s (.inl (.inl (by simpa [C.optRefs] using h)))⟩
          simpa only [Bool.and_eq_true] using this
      · cases st with
        | none => rfl
        | some e =>
          simp only [rej_append, isEmpty_append] at hc
          exact res_disc hS e (hst e rfl)
            ⟨⟨_, hc.1.2.2⟩, hm.1.2, fun s h => hr s (.inl (.inr (by simpa [C.optRefs] using h)))⟩
            (discarded_rvalue hc.1.2.1)
  | .switch e b, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Slice.compStmt, rej_append, isEmpty_append] at hm
    simp only [C.stmtRefs, List.mem_append] at hr
    cases hw
    case switch k hcat hk he _ hb =>
      obtain ⟨hex, hvv⟩ := (res_expr hS e he ⟨⟨_, hc.1.1⟩, hm.1, fun s h => hr s (.inl h)⟩).1 hcat
      have hty : e.ty.ty = .int k := by
        cases h : e.ty.ty <;> rw [h] at hk <;> simp only [switchKindOf, reduceCtorEq] at hk
        split at hk
        · cases hk; rfl
        · cases hk
      replace hvv := hvv.strict fun h => by obtain ⟨p, hp⟩ := h.ptr; rw [hp] at hty; cases hty
      have hsl : Slice.QualType.slice? e.ty = some (.int k) := slice_int_of (P := X.P) hvv (by rw [hty]; rfl)
      have hcs := cases_of b hb rfl
      vo_simp [Typed.stmt, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨⟨hex, isIntTy_of_slice hsl⟩,
        (stmt_of hO b (Γ := Γ.enterSwitch k) (hS.mod rfl rfl rfl) hR hb hc.1.2 hm.2 fun s h => hr s (.inr h) :)⟩, fun r hr' => ?_⟩
      have hT : (Γ.enterSwitch k).target = Target.x86_64_linux := hS.target
      obtain ⟨h1, h2⟩ := hcs r hr'
      rw [hT] at h1 h2
      have c1 := constOk_of hsl h1
      have c2 := constOk_of hsl h2
      simp only [Bool.and_eq_true] at c1 c2
      exact ⟨c1.2, c2.2⟩
  | .case _ _ b, _, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt] at hc
    simp only [Slice.compStmt] at hm
    simp only [C.stmtRefs] at hr
    cases hw with
    | case _ _ _ _ hb => vo_simp [Typed.stmt]; exact (stmt_of hO b hS hR hb hc hm hr :)
  | .default b, _, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt] at hc
    simp only [Slice.compStmt] at hm
    simp only [C.stmtRefs] at hr
    cases hw with
    | default _ hb => vo_simp [Typed.stmt]; exact (stmt_of hO b hS hR hb hc hm hr :)
  | .label _ b, _, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmt] at hc
    simp only [Slice.compStmt] at hm
    simp only [C.stmtRefs] at hr
    cases hw with
    | label hb => vo_simp [Typed.stmt]; exact (stmt_of hO b hS hR hb hc hm hr :)
  | .ret (some e), Γ, _, _, hS, hR, hw, hc, hm, hr => by
    rw [Slice.checkStmt] at hc
    split at hc
    · -- `return x;` of a structure returned in memory (`Typed.retMem`).
      rename_i hmo
      simp only [Bool.and_eq_true] at hmo
      cases hw with
      | retSome _ hte _ _ he =>
        rw [hR] at hte
        rw [Typed.stmt.eq_def]
        simp only [retMem_of hS hO hmo.1 hmo.2 hte he, Bool.or_true]
    simp only [rej_append, isEmpty_append] at hc
    simp only [Slice.compStmt] at hm
    simp only [C.stmtRefs, C.optRefs] at hr
    have hne : e.ty.ty ≠ .void := by
      intro h; have := hc.1; rw [h] at this; simp [reject_ne] at this
    cases hw with
    | retSome hcat hte _ _ he =>
      obtain ⟨hex, hvv⟩ := (res_expr hS e he ⟨⟨_, hc.2⟩, hm, hr⟩).1 hcat
      rw [hR] at hte
      cases hmr : mr
      case true =>
        -- A structure result returned in memory has only `return x;`.
        obtain ⟨-, c, hc'⟩ := hO.mem hmr
        have hte' : e.ty.ty.erase = .composite c := by rw [hte, hc']; rfl
        exact (valTyV_notComp hvv c (erase_eq_comp hte')).elim
      rcases hO.ret hmr with h | h
      · rw [nonAtomic_sig (sigTy_of_par h.parTy).2] at hte
        have hsm := hvv.same h.valTyV hte
        have hrs : ((Slice.QualType.sliceV? ret).isSome || (Slice.QualType.flt? ret).isSome) = true := by
          rcases h with h | h
          · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
            simp [Lower.sliceV_of_slicePG hτ]
          · simp [h]
        rw [Typed.stmt.eq_def]
        simp only [Typed.sameVal, hsm.1, hsm.2.1, beq_self_eq_true, Bool.and_self, hex, hrs, Bool.true_or]
      · rw [(void_quals h).2] at hte
        exact absurd (erase_eq_void hte) hne
  | .ret none, Γ, _, _, _, hR, hw, _, _, _ => by
    cases hw with
    | retNone hv _ =>
      rw [hR] at hv
      cases hmr : mr
      case true =>
        obtain ⟨-, c, hc'⟩ := hO.mem hmr
        rw [hc'] at hv; cases hv
      rcases hO.ret hmr with h | h
      · exact absurd hv h.not_void
      · rw [Typed.stmt]; exact h
  | .null, _, _, _, _, _, _, _, _, _ | .break, _, _, _, _, _, _, _, _, _
  | .continue, _, _, _, _, _, _, _, _, _ | .goto _, _, _, _, _, _, _, _, _, _ => by simp [Typed.stmt]
  | .vlaBound .., _, _, _, _, _, _, hc, _, _ | .vlaAlloc .., _, _, _, _, _, _, hc, _, _
  | .vlaFree _, _, _, _, _, _, _, hc, _, _
  | .vmDecl _, _, _, _, _, _, _, hc, _, _ | .vmStatic .., _, _, _, _, _, _, hc, _, _
  | .asm .., _, _, _, _, _, _, hc, _, _ | .pragma _, _, _, _, _, _, _, hc, _, _ | .computedGoto _, _, _, _, _, _, _, hc, _, _ => by
    simp [Slice.checkStmt, reject_ne, VerifiedCC.Proof.Lower.SliceCheck.reject_append_ne] at hc
  | .vlaExit .., _, _, _, _, _, _, hc, _, _ => by
    rw [VerifiedCC.Proof.Lower.SliceCheck.vlaExit_ne] at hc
    cases hc
  termination_by s => sizeOf s
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have := VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf ‹_›
         simp_wf
         simp only [Array.mk.sizeOf_spec, Stmt.expr.sizeOf_spec] at this ⊢
         omega)

theorem stmtList_of (hO : Objs X ret mr) : ∀ (ss : List Stmt) {Γ : Env} {loc loc' : SrcPos}, Setting Γ X →
    Γ.ret = ret → StmtsWT Γ ss → (Slice.checkStmtList X.P.enums loc ss true mr).rejections.isEmpty = true →
    (Slice.compStmtList X.P.composites X.P.enums X.P.functions X.vars loc' ss true).rejections.isEmpty = true →
    (∀ x ∈ C.stmtListRefs ss, x ∈ C.usedSyms X.P) → Typed.stmtList X ret ss true false true = true
  | [], _, _, _, _, _, _, _, _, _ => by rw [Typed.stmtList]
  | s :: ss, Γ, _, _, hS, hR, hw, hc, hm, hr => by
    simp only [Slice.checkStmtList, rej_append, isEmpty_append] at hc
    simp only [Slice.compStmtList, rej_append, isEmpty_append] at hm
    simp only [C.stmtListRefs, List.mem_append] at hr
    cases hw
    case cons h1 h2 =>
      vo_simp [Typed.stmtList, Bool.and_eq_true]
      exact ⟨(stmt_of hO s hS hR h1 hc.1 hm.1 fun x h => hr x (.inl h) :),
        (stmtList_of hO ss (Γ := Γ.after s) (hS.mod rfl rfl rfl) hR h2 hc.2 hm.2 fun x h => hr x (.inr h) :)⟩
    all_goals simp [Slice.checkStmt, reject_ne, VerifiedCC.Proof.Lower.SliceCheck.reject_append_ne', rej_append, Slice.reject] at hc
  termination_by ss => sizeOf ss
end

end VerifiedCC.Proof.WellTyped
