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

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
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
    Succ (exprStmt X e) StOk := by
  unfold exprStmt
  exact Succ.bind (succ_sub' (rvalue_succ hc.E e h)) fun _ hr => Succ.pure hr.2

theorem succ_condStmt {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {c : Ast.Expr} (h : Typed1.expr Y c = true)
    (hs : Typed1.isScalar c = true) : Succ (condStmt X c) (fun r => StOk r.1) := by
  obtain ⟨τ, hτ⟩ := scalar_of hs
  unfold condStmt
  exact Succ.mono (succ_sub' (P := fun _ => True) (Succ.bindVal (rvalue_succ hc.E c h) hτ fun v hv =>
    succ_condOf (hv ▸ sty_scalar τ))) fun _ h => h.2

theorem succ_loopTest {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {c : Ast.Expr} (h : Typed1.expr Y c = true)
    (hs : Typed1.isScalar c = true) :
    Succ (loopTest X c) (fun r => (∀ r' d, 0 < d → r.check r' d = true) ∧ r.binders = [] ∧ r.jumpFree = true) := by
  unfold loopTest
  refine Succ.bind (succ_condStmt hc h hs) fun ⟨sc, w, sg, ec⟩ hr => Succ.pure ⟨fun r' d hd => ?_, ?_, ?_⟩
  · show (sc.check r' d && (true && decide (0 < d))) = true
    rw [hr.1]; simp [hd]
  · show sc.binders ++ ([] ++ []) = []
    rw [hr.2.1]; rfl
  · show (sc.jumpFree && (true && true)) = true
    rw [hr.2.2]; rfl

theorem succ_zeroStores (base : Expr .ptr) {es : Nat} (hb : (bitsOf (8 * es)).isSome = true) :
    ∀ n off, Succ (zeroStores base es off n) (· = [])
  | 0, _ => by rw [zeroStores]; exact Succ.pure rfl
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
  rcases ctype_slice ht with ⟨k, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · cases k <;> simp [Slice1.intKindOk] at hk <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨8, rfl, rfl⟩

theorem succ_initStep {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {s : SlotId} {ty : QualType} {st : InitStep}
    (h : Typed1.initStep Y ty st = true) : Succ (initStep X s ty st) StOk := by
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
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindVal (rvalue_succ hc.E e he) (hte.trans hτ) fun v hv =>
        Succ.bind (succ_asTy hv) fun _ _ => Succ.bind (succ_offsetAddr _ _) fun _ _ => succ_emitI _)) fun _ hr => ?_
      exact Succ.pure hr.2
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
            exact Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
              Succ.bind (succ_zeroStores _ hb _ 0) fun _ h => by subst h; exact Succ.pure trivial)) fun _ hr =>
              Succ.pure hr.2
        · cases h
      · obtain ⟨τ', hτ'⟩ : ∃ τ', Slice1.QualType.slice? (QualType.mk t qs w) = some τ' := by
          cases h' : Slice1.QualType.slice? (QualType.mk t qs w) <;> simp [h'] at h
          exact ⟨_, rfl⟩
        obtain ⟨es, hes, hb⟩ := scalarSize_slice hτ'
        obtain ⟨t', qs', w', heq, -, ht⟩ := slice_ty hτ'
        cases heq
        rcases ctype_slice ht with ⟨_, -, rfl, rfl⟩ | ⟨q', τ'', rfl, rfl⟩ <;>
        · dsimp only [QualType.ty] at hes ⊢
          rw [hes]
          exact Succ.bind (Succ.pure (P := (· = (1, es))) rfl) fun r hr => by
            subst hr
            exact Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
              Succ.bind (succ_zeroStores _ hb _ 0) fun _ h => by subst h; exact Succ.pure trivial)) fun _ hr =>
              Succ.pure hr.2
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

theorem seqList_check (r : Option Sty) (d : Nat) :
    ∀ l : List Lc.Stmt, (seqList l).check r d = l.all (·.check r d)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show (st.check r d && (seqList (st' :: l)).check r d) = _
    rw [seqList_check r d (st' :: l)]; simp

theorem seqList_binders : ∀ l : List Lc.Stmt, (seqList l).binders = l.flatMap (·.binders)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show st.binders ++ (seqList (st' :: l)).binders = _
    rw [seqList_binders (st' :: l)]; simp

theorem seqList_jumpFree : ∀ l : List Lc.Stmt, (seqList l).jumpFree = l.all (·.jumpFree)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show (st.jumpFree && (seqList (st' :: l)).jumpFree) = _
    rw [seqList_jumpFree (st' :: l)]; simp

theorem StOk.check {st : Lc.Stmt} (h : StOk st) (r : Option Sty) (d : Nat) : st.check r d = true := h.1 r d

theorem succ_mapM_all {α β : Type} {f : α → LM β} {R : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) R) → Succ (l.mapM f) (fun bs => ∀ b ∈ bs, R b)
  | [], _ => Succ.pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Succ.bind (h a (by simp)) fun b hb =>
      Succ.bind (succ_mapM_all fun c hc => h c (by simp [hc])) fun bs hbs => Succ.pure (by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hb) (fun hx => hbs x hx))

theorem succ_mapM_filterMap {α β : Type} {f : α → LM β} {g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) (fun b => g a = some b)) → Succ (l.mapM f) (· = l.filterMap g)
  | [], _ => Succ.pure rfl
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Succ.bind (h a (by simp)) fun b hb =>
      Succ.bind (succ_mapM_filterMap fun c hc => h c (by simp [hc])) fun bs hbs => Succ.pure (by
        simp [List.filterMap_cons, hb, hbs])

/-- The lowered result type agrees with the C one. -/
def RetOk (ret : QualType) (sret : Option Sty) : Prop :=
  (∀ τ, Slice1.QualType.slice? ret = some τ → sret = some (sty τ)) ∧ (Slice1.isVoidTy ret = true → sret = none)

/-- A lowered statement: it passes `Stmt.check` at every depth, and its
scopes bind the slots of the source's blocks' objects, in order. -/
def SOk (sret : Option Sty) (X : SCtx) (s : Ast.Stmt) (st : Lc.Stmt) : Prop :=
  (∀ d, st.check sret d = true) ∧ st.binders = (Typed1.blockVars s).filterMap X.E.slotOf ∧ st.jumpFree = true

mutual
/-- **Statements**: lowering a `Typed1` statement succeeds, with a
well-formed result. -/
theorem stmt_succ {Y : Typed1.Ctx} {ret : QualType} {sret : Option Sty} (hr : RetOk ret sret) :
    ∀ (X : SCtx) (st : Ast.Stmt), SCompat X Y → Typed1.stmt Y ret st = true → Succ (stmt X st) (SOk sret X st)
  | X, .expr e, hc, h => by
    simp only [Typed1.stmt] at h
    rw [stmt]
    exact Succ.mono (succ_exprStmt hc h) fun r h' => ⟨fun d => h'.check _ d, by simp [h'.2.1, Typed1.blockVars], h'.2.2⟩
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
      refine Succ.bind (succ_mapM_all fun st hst => succ_initStep hc (h st hst)) fun ss hss => Succ.pure ⟨?_, ?_, ?_⟩
      · intro d; rw [seqList_check]; simp only [List.all_eq_true]; exact fun st hst => (hss st hst).check _ d
      · rw [seqList_binders]; simp only [Typed1.blockVars, List.filterMap_nil]
        simp only [List.flatMap_eq_nil_iff]; exact fun st hst => (hss st hst).2.1
      · rw [seqList_jumpFree]; simp only [List.all_eq_true]; exact fun st hst => (hss st hst).2.2
    · cases h
  | X, .block xs body, hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hxs, hb⟩ := h
    rw [stmt]
    refine Succ.bind (succ_mapM_filterMap (g := X.E.slotOf) fun x hx => ?_) fun ss hss =>
      Succ.bind (stmts_succ hr X body hc hb) fun b hb' => Succ.pure ⟨fun d => hb'.1 d, ?_, hb'.2.2⟩
    · obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.E.slot x (hxs x hx))
      rw [hs]; exact Succ.pure rfl
    · show ss ++ b.binders = _
      rw [hss, hb'.2.1]; simp [Typed1.blockVars]
  | X, .ite c t e, hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, ht, he⟩ := h
    rw [stmt]
    refine Succ.bind (succ_condStmt hc hcc hs) fun ⟨sc, _, _, _⟩ hsc => ?_
    refine Succ.bind (stmt_succ hr X t hc ht) fun t' ht' => Succ.bind (stmt_succ hr X e hc he) fun e' he' =>
      Succ.pure ⟨fun d => ?_, ?_, ?_⟩
    · show (sc.check sret d && (t'.check sret d && e'.check sret d)) = true
      rw [hsc.check, ht'.1, he'.1]; rfl
    · show sc.binders ++ (t'.binders ++ e'.binders) = _
      rw [hsc.2.1, ht'.2.1, he'.2.1]; simp [Typed1.blockVars]
    · show (sc.jumpFree && (t'.jumpFree && e'.jumpFree)) = true
      rw [hsc.2.2, ht'.2.2, he'.2.2]; rfl
  | X, .while c b, hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, hb⟩ := h
    rw [stmt]
    refine Succ.bind (succ_loopTest hc hcc hs) fun test ht =>
      Succ.bind (stmt_succ hr X.loopBody b hc.loopBody hb) fun b' hb' => Succ.pure ⟨fun d => ?_, ?_, ?_⟩
    · show (test.check sret (d + 1) && b'.check sret (d + 1 + 1)) = true
      rw [ht.1 _ _ (by omega), hb'.1]; rfl
    · show test.binders ++ b'.binders = _
      rw [ht.2.1, hb'.2.1]; simp [Typed1.blockVars]; rfl
    · show (test.jumpFree && b'.jumpFree) = true
      rw [ht.2.2, hb'.2.2]; rfl
  | X, .ret (some e), hc, h => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc, beq_iff_eq] at h
    obtain ⟨he, hs, hte⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    rw [stmt]
    refine Succ.bind (succ_sub' (rvalue_succ hc.E e he)) fun ⟨s, v⟩ ⟨hv, hst⟩ => Succ.pure ⟨fun d => ?_, ?_, ?_⟩
    · obtain ⟨v', rfl, hv'⟩ := hv τ (hte.trans hτ)
      show (s.check sret d && (some v'.1 == sret)) = true
      rw [hst.check, hv', hr.1 τ hτ]; simp
    · show s.binders ++ [] = _
      rw [hst.2.1]; simp [Typed1.blockVars]
    · show (s.jumpFree && true) = true
      rw [hst.2.2]; rfl
  | X, .ret none, _, h => by
    simp only [Typed1.stmt] at h
    rw [stmt]
    exact Succ.pure ⟨fun d => by show (none == sret) = true; rw [hr.2 h]; rfl, by simp [Typed1.blockVars]; rfl, rfl⟩
  | X, .null, _, _ => by
    rw [stmt]; exact Succ.pure ⟨fun _ => rfl, by simp [Typed1.blockVars]; rfl, rfl⟩
  | _, (.doWhile _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.for _ _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.switch _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.case _ _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.default _), _, h => by simp [Typed1.stmt] at h
  | _, (.label _ _), _, h => by simp [Typed1.stmt] at h
  | _, (.goto _), _, h => by simp [Typed1.stmt] at h
  | _, .break, _, h => by simp [Typed1.stmt] at h
  | _, .continue, _, h => by simp [Typed1.stmt] at h

theorem stmts_succ {Y : Typed1.Ctx} {ret : QualType} {sret : Option Sty} (hr : RetOk ret sret) :
    ∀ (X : SCtx) (ss : Array Ast.Stmt), SCompat X Y → Typed1.stmts Y ret ss = true →
      Succ (stmts X ss) (fun st => (∀ d, st.check sret d = true) ∧
        st.binders = (Typed1.blockVarsArr ss).filterMap X.E.slotOf ∧ st.jumpFree = true)
  | X, ⟨ss⟩, hc, h => by
    rw [stmts]
    simp only [Typed1.stmts] at h
    refine Succ.bind (stmtList_succ hr X ss hc h) fun l hl => Succ.pure ⟨fun d => ?_, ?_, ?_⟩
    · rw [seqList_check]; simp only [List.all_eq_true]; exact fun st hst => hl.1 st hst d
    · rw [seqList_binders, hl.2.1]; rfl
    · rw [seqList_jumpFree]; simp only [List.all_eq_true]; exact hl.2.2

theorem stmtList_succ {Y : Typed1.Ctx} {ret : QualType} {sret : Option Sty} (hr : RetOk ret sret) :
    ∀ (X : SCtx) (ss : List Ast.Stmt), SCompat X Y → Typed1.stmtList Y ret ss = true →
      Succ (stmtList X ss) (fun l => (∀ st ∈ l, ∀ d, st.check sret d = true) ∧
        l.flatMap (·.binders) = (Typed1.blockVarsList ss).filterMap X.E.slotOf ∧ ∀ st ∈ l, st.jumpFree = true)
  | X, [], _, _ => by rw [stmtList]; exact Succ.pure ⟨by simp, by simp [Typed1.blockVarsList], by simp⟩
  | X, st :: ss, hc, h => by
    simp only [Typed1.stmtList, Bool.and_eq_true] at h
    rw [stmtList]
    exact Succ.bind (stmt_succ hr X st hc h.1) fun s hs => Succ.bind (stmtList_succ hr X ss hc h.2) fun l hl =>
      Succ.pure ⟨by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hs.1) (fun hx => hl.1 x hx), by
        simp [Typed1.blockVarsList, hs.2.1, hl.2.1], by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hs.2.2) (fun hx => hl.2.2 x hx)⟩
end

end VerifiedCC.Proof.Lower
