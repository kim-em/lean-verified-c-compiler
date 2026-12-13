/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rvalue

/-!
# The lowering of `Typed1` statements, functions and units succeeds

The success half of `Lower.total` (`docs/design/COMPILER-ARCH.md`,
*Lowering*, *Totality*): `lower_succeeds`, for a unit in the first slice,
within the bounds of `Bounds1`, with the typing facts of `Typed1`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice1 (Ty)

/-! ### Monadic lists -/

theorem succ_mapM {α β : Type} {f : α → LM β} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) (fun _ => True)) → Succ (l.mapM f) (fun _ => True)
  | [], _ => Succ.pure trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Succ.bind (h a (by simp)) fun _ _ =>
      Succ.bind (succ_mapM fun b hb => h b (by simp [hb])) fun _ _ => Succ.pure trivial

theorem succ_forM {α : Type} {f : α → LM PUnit} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) (fun _ => True)) → Succ (l.forM f) (fun _ => True)
  | [], _ => Succ.pure trivial
  | a :: l, h => by
    simp only [List.forM]
    exact Succ.bind (h a (by simp)) fun _ _ => succ_forM fun b hb => h b (by simp [hb])

/-! ### Statement contexts -/

/-- The statement context of the lowering agrees with the typing
context. -/
structure SCompat (X : SCtx) (Y : Typed1.Ctx) : Prop where
  E : Compat X.E Y
  T : Y.T = Target.x86_64_linux
  vars : X.vars = Y.vars

theorem succ_exprStmt {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {e : Ast.Expr} (h : Typed1.expr Y e = true) :
    Succ (exprStmt X e) (fun _ => True) := by
  unfold exprStmt
  exact Succ.bind (succ_sub (rvalue_succ hc.E e h)) fun _ _ => Succ.pure trivial

theorem succ_condStmt {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {c : Ast.Expr} (h : Typed1.expr Y c = true)
    (hs : Typed1.isScalar c = true) : Succ (condStmt X c) (fun _ => True) := by
  obtain ⟨τ, hτ⟩ := scalar_of hs
  unfold condStmt
  exact Succ.mono (succ_sub (P := fun _ => True) (Succ.bindVal (rvalue_succ hc.E c h) hτ fun v hv =>
    succ_condOf (hv ▸ sty_scalar τ))) fun _ _ => trivial

theorem succ_loopTest {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {c : Ast.Expr} (h : Typed1.expr Y c = true)
    (hs : Typed1.isScalar c = true) : Succ (loopTest X c) (fun _ => True) := by
  unfold loopTest
  exact Succ.bind (succ_condStmt hc h hs) fun _ _ => Succ.pure trivial

theorem succ_zeroStores (base : Expr .ptr) {es : Nat} (hb : (bitsOf (8 * es)).isSome = true) :
    ∀ n off, Succ (zeroStores base es off n) (fun _ => True)
  | 0, _ => by rw [zeroStores]; exact Succ.pure trivial
  | n + 1, off => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb
    rw [zeroStores]
    dsimp only
    rw [hw]
    exact Succ.bind (Succ.pure (P := fun _ => True) trivial) fun _ _ => Succ.bind (succ_offsetAddr _ _) fun _ _ =>
      Succ.bind (succ_emitI _) fun _ _ => succ_zeroStores base hb n _

/-- The scalar types of the slice have sizes the lowering stores zeros
of. -/
theorem scalarSize_slice {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    ∃ es, C.scalarSize Target.x86_64_linux q.ty = some es ∧ (bitsOf (8 * es)).isSome = true := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · exact ⟨4, rfl, rfl⟩
  · exact ⟨8, rfl, rfl⟩

theorem succ_initStep {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {s : SlotId} {ty : QualType} {st : InitStep}
    (h : Typed1.initStep Y ty st = true) : Succ (initStep X s ty st) (fun _ => True) := by
  cases st with
  | store path e =>
    simp only [Typed1.initStep] at h
    rw [initStep, hc.E.T]
    rw [hc.T] at h
    split at h
    · rename_i off sty hsub
      rw [hsub]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hs, he⟩, hte⟩ := h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      dsimp only
      refine Succ.bind (succ_styOf hτ) fun t ht => ?_
      refine Succ.bind (succ_alignOfQ hτ) fun _ _ => ?_
      subst ht
      refine Succ.bind (succ_sub (P := fun _ => True) (Succ.bindVal (rvalue_succ hc.E e he) (hte.trans hτ) fun v hv =>
        Succ.bind (succ_asTy hv) fun _ _ => Succ.bind (succ_offsetAddr _ _) fun _ _ => succ_emitI _)) fun _ _ => ?_
      exact Succ.pure trivial
    · cases h
  | zero path =>
    simp only [Typed1.initStep] at h
    rw [initStep, hc.E.T]
    rw [hc.T] at h
    split at h
    · rename_i off sty hsub
      rw [hsub]
      dsimp only
      obtain ⟨t, qs, w⟩ := sty
      unfold Slice1.QualType.object? at h
      split at h
      · rename_i e n' qs' w' heq
        cases heq
        split at h
        · obtain ⟨τe, hτe⟩ : ∃ τe, Slice1.QualType.slice? e = some τe := by
            cases h' : Slice1.QualType.slice? e <;> simp [h'] at h
            exact ⟨_, rfl⟩
          obtain ⟨es, hes, hb⟩ := scalarSize_slice hτe
          obtain ⟨et, eq, ew⟩ := e
          dsimp only [QualType.ty] at hes ⊢
          rw [hes]
          exact Succ.bind (Succ.pure (P := (· = (n', es))) rfl) fun r hr => by
            subst hr
            exact Succ.bind (succ_sub (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
              Succ.bind (succ_zeroStores _ hb _ 0) fun _ _ => succ_forM fun _ _ => succ_emit _)) fun _ _ =>
              Succ.pure trivial
        · cases h
      · obtain ⟨τ', hτ'⟩ : ∃ τ', Slice1.QualType.slice? (QualType.mk t qs w) = some τ' := by
          cases h' : Slice1.QualType.slice? (QualType.mk t qs w) <;> simp [h'] at h
          exact ⟨_, rfl⟩
        obtain ⟨es, hes, hb⟩ := scalarSize_slice hτ'
        obtain ⟨t', qs', w', heq, -, ht⟩ := slice_ty hτ'
        cases heq
        rcases ctype_slice ht with ⟨rfl, rfl⟩ | ⟨q', τ'', rfl, rfl⟩ <;>
        · dsimp only [QualType.ty] at hes ⊢
          rw [hes]
          exact Succ.bind (Succ.pure (P := (· = (1, es))) rfl) fun r hr => by
            subst hr
            exact Succ.bind (succ_sub (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
              Succ.bind (succ_zeroStores _ hb _ 0) fun _ _ => succ_forM fun _ _ => succ_emit _)) fun _ _ =>
              Succ.pure trivial
    · cases h
  | string => simp [Typed1.initStep] at h

theorem varTy_some {Y : Typed1.Ctx} {x : String} {ty : QualType} (h : Y.varTy x = some ty) :
    ∃ lv, Y.vars.find? (·.name == x) = some lv ∧ lv.type = ty := by
  unfold Typed1.Ctx.varTy at h
  cases h' : Y.vars.find? (·.name == x) with
  | none => rw [h'] at h; cases h
  | some lv => rw [h'] at h; cases h; exact ⟨lv, rfl, rfl⟩

theorem SCompat.loopBody {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) : SCompat X.loopBody Y :=
  ⟨hc.E, hc.T, hc.vars⟩

mutual
/-- **Statements**: lowering a `Typed1` statement succeeds. -/
theorem stmt_succ {Y : Typed1.Ctx} {ret : QualType} :
    ∀ (X : SCtx) (st : Ast.Stmt), SCompat X Y → Typed1.stmt Y ret st = true → Succ (stmt X st) (fun _ => True)
  | X, .expr e, hc, h => by
    simp only [Typed1.stmt] at h
    rw [stmt]; exact succ_exprStmt hc h
  | X, .init x steps, hc, h => by
    simp only [Typed1.stmt] at h
    split at h
    · rename_i ty hty
      obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.E.slot x (by rw [hty]; rfl))
      obtain ⟨lv, hlv, hlt⟩ := varTy_some hty
      rw [stmt, hs]
      dsimp only
      rw [hc.vars, hlv]
      dsimp only
      subst hlt
      simp only [List.all_eq_true] at h
      exact Succ.bind (succ_mapM fun st hst => succ_initStep hc (h st hst)) fun _ _ => Succ.pure trivial
    · cases h
  | X, .block xs body, hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hxs, hb⟩ := h
    rw [stmt]
    refine Succ.bind (succ_mapM fun x hx => ?_) fun _ _ => Succ.bind (stmts_succ X body hc hb) fun _ _ =>
      Succ.pure trivial
    obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.E.slot x (hxs x hx))
    rw [hs]; exact Succ.pure trivial
  | X, .ite c t e, hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, ht, he⟩ := h
    rw [stmt]
    refine Succ.bind (succ_condStmt hc hcc hs) fun ⟨_, _, _, _⟩ _ => ?_
    exact Succ.bind (stmt_succ X t hc ht) fun _ _ => Succ.bind (stmt_succ X e hc he) fun _ _ => Succ.pure trivial
  | X, .while c b, hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, hb⟩ := h
    rw [stmt]
    exact Succ.bind (succ_loopTest hc hcc hs) fun _ _ =>
      Succ.bind (stmt_succ X.loopBody b hc.loopBody hb) fun _ _ => Succ.pure trivial
  | X, .ret (some e), hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    rw [stmt]
    exact Succ.bind (succ_sub (rvalue_succ hc.E e h.1)) fun ⟨_, _⟩ _ => Succ.pure trivial
  | X, .ret none, _, _ => by rw [stmt]; exact Succ.pure trivial
  | X, .null, _, _ => by rw [stmt]; exact Succ.pure trivial
  | _, (.doWhile _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.for _ _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.switch _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.case _ _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.default _), _, h => by simp [Typed1.stmt] at h
  | _, (.label _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.goto _), _, h => by simp [Typed1.stmt] at h
  | _, .break, _, h => by simp [Typed1.stmt] at h
  | _, .continue, _, h => by simp [Typed1.stmt] at h

theorem stmts_succ {Y : Typed1.Ctx} {ret : QualType} :
    ∀ (X : SCtx) (ss : Array Ast.Stmt), SCompat X Y → Typed1.stmts Y ret ss = true → Succ (stmts X ss) (fun _ => True)
  | X, ⟨ss⟩, hc, h => by
    rw [stmts]
    simp only [Typed1.stmts] at h
    exact Succ.bind (stmtList_succ X ss hc h) fun _ _ => Succ.pure trivial

theorem stmtList_succ {Y : Typed1.Ctx} {ret : QualType} :
    ∀ (X : SCtx) (ss : List Ast.Stmt), SCompat X Y → Typed1.stmtList Y ret ss = true →
      Succ (stmtList X ss) (fun _ => True)
  | X, [], _, _ => by rw [stmtList]; exact Succ.pure trivial
  | X, st :: ss, hc, h => by
    simp only [Typed1.stmtList, Bool.and_eq_true] at h
    rw [stmtList]
    exact Succ.bind (stmt_succ X st hc h.1) fun _ _ => Succ.bind (stmtList_succ X ss hc h.2) fun _ _ =>
      Succ.pure trivial
end

end VerifiedCC.Proof.Lower
