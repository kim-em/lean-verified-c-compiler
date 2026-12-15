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

theorem stOk_zeroBody (base : Expr .ptr) (es k : Nat) (w : Bits) (i : Temp .offset) (p : Temp .ptr) :
    StOk (.loop (zeroBody base es k w i p)) :=
  ⟨fun _ _ => by simp [Lc.Stmt.check, zeroBody, Instr.sigOk], rfl, rfl⟩

theorem succ_zeroLoop (base : Expr .ptr) {es : Nat} (hb : (bitsOf (8 * es)).isSome = true) (k : Nat) :
    Succ (zeroLoop base es k) (fun _ => True) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb
  unfold zeroLoop
  rw [hw]
  dsimp only
  split
  · exact succ_emitI _
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_fresh _) fun _ _ =>
    Succ.bind (succ_emitI _) fun _ _ => succ_emit _ (stOk_zeroBody ..)

/-- The scalar types of the slice have sizes the lowering stores zeros
of. -/
theorem scalarSize_slice {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    ∃ es, C.scalarSize Target.x86_64_linux q.ty = some es ∧ (bitsOf (8 * es)).isSome = true := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨k, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · cases k <;> simp [Slice1.intKindOk] at hk <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨8, rfl, rfl⟩

/-- A zero initialisation's shape exists for an object with a size, and
its stores have a width. -/
theorem zeroShape_ok {T : Target} {cs : Array Composite} {q : QualType} {n : Nat}
    (h : C.objSize T cs q.ty = some n) :
    ∃ k es, zeroShape T cs q = some (k, es) ∧ (bitsOf (8 * es)).isSome = true := by
  unfold zeroShape
  simp only
  split
  · rename_i n' es' hel
    split
    · rename_i hb; exact ⟨_, _, rfl, hb⟩
    · rw [h]; exact ⟨_, _, rfl, rfl⟩
  · rw [h]; exact ⟨_, _, rfl, rfl⟩

theorem zeroShape_bits {T : Target} {cs : Array Composite} {q : QualType} {k es : Nat}
    (h : zeroShape T cs q = some (k, es)) : (bitsOf (8 * es)).isSome = true := by
  unfold zeroShape at h
  simp only at h
  split at h
  · split at h
    · cases h; assumption
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h; cases he; rfl
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h; cases he; rfl

theorem zeroAt_bits {T : Target} {cs : Array Composite} {ty : QualType} {i : InitStep} {off k es : Nat}
    (h : zeroAt T cs ty i = some (off, k, es)) : (bitsOf (8 * es)).isSome = true := by
  cases i with
  | store _ _ => simp [zeroAt] at h
  | string _ _ _ => simp [zeroAt] at h
  | zero path =>
    unfold zeroAt at h
    split at h
    · cases h
    · split at h
      · rename_i o sty _
        obtain ⟨⟨k', e'⟩, hz, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        exact zeroShape_bits hz
      · cases h

/-- The groups of `initGroups`: a step of the list, or a run of zeros of
elements of a store width. -/
theorem initGroups_mem {T : Target} {cs : Array Composite} {ty : QualType} :
    ∀ {l : List InitStep} {g : InitGroup}, g ∈ initGroups T cs ty l →
      (∃ i ∈ l, g = .one i) ∨ ∃ off es k, g = .run off es k ∧ (bitsOf (8 * es)).isSome = true
  | [], _, h => by simp [initGroups] at h
  | i :: rest, g, h => by
    have ih : ∀ g ∈ initGroups T cs ty rest,
        (∃ j ∈ i :: rest, g = .one j) ∨ ∃ off es k, g = .run off es k ∧ (bitsOf (8 * es)).isSome = true :=
      fun g hg => (initGroups_mem hg).imp (fun ⟨j, hj, e⟩ => ⟨j, List.mem_cons_of_mem _ hj, e⟩) id
    have hone : ∀ g ∈ InitGroup.one i :: initGroups T cs ty rest,
        (∃ j ∈ i :: rest, g = .one j) ∨ ∃ off es k, g = .run off es k ∧ (bitsOf (8 * es)).isSome = true := by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl ⟨i, List.mem_cons_self .., rfl⟩
      · exact ih g hg
    simp only [initGroups] at h
    revert h
    generalize initGroups T cs ty rest = gs at ih hone
    unfold groupCons
    split
    · rename_i off k es off' es' K gs' hz
      split
      · intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨_, _, _, rfl, zeroAt_bits hz⟩
        · exact ih g (List.mem_cons_of_mem _ h)
      · exact hone g
    · rename_i off k es j gs' hz
      split
      · split
        · intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨_, _, _, rfl, zeroAt_bits hz⟩
          · exact ih g (List.mem_cons_of_mem _ h)
        · exact hone g
      · exact hone g
    · exact hone g

theorem succ_initStep {X : SCtx} {Y : Typed1.Ctx} (hc : SCompat X Y) {s : SlotId} {ty : QualType} {st : InitStep}
    (h : Typed1.initStep Y ty st = true) : Succ (initStep X s ty st) StOk := by
  cases st with
  | store path e =>
    simp only [Typed1.initStep] at h
    rw [initStep, hc.E.T, hc.E.P]
    rw [hc.T] at h
    split at h
    · rename_i off sty hsub
      rw [hsub]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hs, he⟩, hte⟩, -⟩ := h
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
    rw [initStep, hc.E.T, hc.E.P]
    rw [hc.T] at h
    split at h
    · rename_i off sty hsub
      rw [hsub]
      dsimp only
      unfold Typed1.fits at h
      rw [hc.T] at h
      split at h
      · rename_i n N hn _
        obtain ⟨k, es, hz, hb⟩ := zeroShape_ok hn
        rw [hz]
        exact Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
          succ_zeroLoop _ hb _)) fun _ hr =>
          Succ.pure hr.2
      · cases h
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

/-- The `exit`s of `break` and `continue` in the context `X` leave only
enclosing `block`s and `loop`s at depth `d`. -/
def DepthOk (X : SCtx) (d : Nat) : Prop := (∀ n, X.brk = some n → n < d) ∧ ∀ n, X.cont = some n → n < d

/-- `break` and `continue` have a target in the context `X` where the
statement is inside a loop (`Typed1.jumps`'s `inLoop`). -/
def InLoop (X : SCtx) (lp : Bool) : Prop := lp = true → X.brk.isSome = true ∧ X.cont.isSome = true

theorem depthOk_loopBody (X : SCtx) (d : Nat) : DepthOk X.loopBody (d + 1 + 1) :=
  ⟨fun n h => by cases h; omega, fun n h => by cases h; omega⟩

theorem inLoop_loopBody (X : SCtx) : InLoop X.loopBody true := fun _ => ⟨rfl, rfl⟩

/-- A lowered statement: it passes `Stmt.check` at every depth where its
`exit`s leave only enclosing constructs, and its scopes bind the slots
of the source's blocks' objects, in order. -/
def SOk (sret : Option Sty) (X : SCtx) (s : Ast.Stmt) (st : Lc.Stmt) : Prop :=
  (∀ d, DepthOk X d → st.check sret d = true) ∧ st.binders = (Typed1.blockVars s).filterMap X.E.slotOf ∧
    st.jumpFree = true

mutual
/-- **Statements**: lowering a `Typed1` statement succeeds, with a
well-formed result. -/
theorem stmt_succ {Y : Typed1.Ctx} {ret : QualType} {sret : Option Sty} (hr : RetOk ret sret) :
    ∀ (X : SCtx) (st : Ast.Stmt) (lp : Bool), SCompat X Y → InLoop X lp → Typed1.stmt Y ret st = true →
      Typed1.jumps lp st = true → Succ (stmt X st) (SOk sret X st)
  | X, .expr e, _, hc, _, h, _ => by
    simp only [Typed1.stmt] at h
    rw [stmt]
    exact Succ.mono (succ_exprStmt hc h) fun r h' => ⟨fun d _ => h'.check _ d, by simp [h'.2.1, Typed1.blockVars], h'.2.2⟩
  | X, .init x steps, _, hc, _, h, _ => by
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
      have hpre : Succ (initPreL X sl lv.type) (fun ss => ∀ b ∈ ss, StOk b) := by
        unfold initPreL
        split
        · rename_i hco
          exact Succ.bind (succ_initStep hc (h _ (by simp [C.initPre, hco]))) fun b hb =>
            Succ.pure (by simpa using hb)
        · exact Succ.pure (by simp)
      have hgs : Succ ((initGroups X.E.T X.E.P.composites lv.type steps.toList).mapM (initGroup X sl lv.type))
          (fun ss => ∀ b ∈ ss, StOk b) := by
        refine succ_mapM_all fun g hg => ?_
        rcases initGroups_mem hg with ⟨i, hi, rfl⟩ | ⟨off, es, k, rfl, hb⟩
        · exact succ_initStep hc (h i (by simp [C.initPre, hi]))
        · rw [initGroup]
          exact Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
            succ_zeroLoop _ hb _)) fun _ hr => Succ.pure hr.2
      refine Succ.bind hpre fun pre hpre' => Succ.bind hgs fun ss' hss' => ?_
      have hss : ∀ st ∈ pre ++ ss', StOk st := fun st hst =>
        (List.mem_append.1 hst).elim (hpre' st) (hss' st)
      refine Succ.pure ⟨?_, ?_, ?_⟩
      · intro d _; rw [seqList_check]; simp only [List.all_eq_true]; exact fun st hst => (hss st hst).check _ d
      · rw [seqList_binders]; simp only [Typed1.blockVars, List.filterMap_nil]
        simp only [List.flatMap_eq_nil_iff]; exact fun st hst => (hss st hst).2.1
      · rw [seqList_jumpFree]; simp only [List.all_eq_true]; exact fun st hst => (hss st hst).2.2
    · cases h
  | X, .block xs body, lp, hc, hl, h, hj => by
    simp only [Typed1.stmt, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hxs, hb⟩ := h
    rw [stmt]
    refine Succ.bind (succ_mapM_filterMap (g := X.E.slotOf) fun x hx => ?_) fun ss hss =>
      Succ.bind (stmts_succ hr X body lp hc hl hb (by simpa [Typed1.jumps] using hj)) fun b hb' =>
        Succ.pure ⟨fun d hd => hb'.1 d hd, ?_, hb'.2.2⟩
    · obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.E.slot x (hxs x hx))
      rw [hs]; exact Succ.pure rfl
    · show ss ++ b.binders = _
      rw [hss, hb'.2.1]; simp [Typed1.blockVars]
  | X, .ite c t e, lp, hc, hl, h, hj => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, ht, he⟩ := h
    simp only [Typed1.jumps, Bool.and_eq_true] at hj
    rw [stmt]
    refine Succ.bind (succ_condStmt hc hcc hs) fun ⟨sc, _, _, _⟩ hsc => ?_
    refine Succ.bind (stmt_succ hr X t lp hc hl ht hj.1) fun t' ht' =>
      Succ.bind (stmt_succ hr X e lp hc hl he hj.2) fun e' he' => Succ.pure ⟨fun d hd => ?_, ?_, ?_⟩
    · show (sc.check sret d && (t'.check sret d && e'.check sret d)) = true
      rw [hsc.check, ht'.1 d hd, he'.1 d hd]; rfl
    · show sc.binders ++ (t'.binders ++ e'.binders) = _
      rw [hsc.2.1, ht'.2.1, he'.2.1]; simp [Typed1.blockVars]
    · show (sc.jumpFree && (t'.jumpFree && e'.jumpFree)) = true
      rw [hsc.2.2, ht'.2.2, he'.2.2]; rfl
  | X, .while c b, _, hc, _, h, hj => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, hb⟩ := h
    rw [stmt]
    simp only [Typed1.jumps] at hj
    refine Succ.bind (succ_loopTest hc hcc hs) fun test ht =>
      Succ.bind (stmt_succ hr X.loopBody b true hc.loopBody (inLoop_loopBody X) hb hj) fun b' hb' =>
        Succ.pure ⟨fun d _ => ?_, ?_, ?_⟩
    · show (test.check sret (d + 1) && b'.check sret (d + 1 + 1)) = true
      rw [ht.1 _ _ (by omega), hb'.1 _ (depthOk_loopBody X d)]; rfl
    · show test.binders ++ b'.binders = _
      rw [ht.2.1, hb'.2.1]; simp [Typed1.blockVars]; rfl
    · show (test.jumpFree && b'.jumpFree) = true
      rw [ht.2.2, hb'.2.2]; rfl
  | X, .doWhile b c, _, hc, _, h, hj => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc] at h
    obtain ⟨hcc, hs, hb⟩ := h
    simp only [Typed1.jumps] at hj
    rw [stmt]
    refine Succ.bind (stmt_succ hr X.loopBody b true hc.loopBody (inLoop_loopBody X) hb hj) fun b' hb' =>
      Succ.bind (succ_loopTest hc hcc hs) fun test ht => Succ.pure ⟨fun d _ => ?_, ?_, ?_⟩
    · show (b'.check sret (d + 1 + 1) && test.check sret (d + 1)) = true
      rw [ht.1 _ _ (by omega), hb'.1 _ (depthOk_loopBody X d)]; rfl
    · show b'.binders ++ test.binders = _
      rw [ht.2.1, hb'.2.1]; simp [Typed1.blockVars]; rfl
    · show (b'.jumpFree && test.jumpFree) = true
      rw [ht.2.2, hb'.2.2]; rfl
  | X, .for c step b, _, hc, _, h, hj => by
    simp only [Typed1.stmt, Bool.and_eq_true] at h
    obtain ⟨⟨hcc, hst⟩, hb⟩ := h
    simp only [Typed1.jumps] at hj
    have key : ∀ (T S : LM Lc.Stmt),
        Succ T (fun r => (∀ r' d, 0 < d → r.check r' d = true) ∧ r.binders = [] ∧ r.jumpFree = true) →
        Succ S StOk →
        Succ (do
            let test ← T
            let b' ← stmt X.loopBody b
            let st ← S
            pure (Lc.Stmt.loop (.seq test (.seq (.block b') st)))) (SOk sret X (.for c step b)) :=
      fun T S htest hstep =>
        Succ.bind htest fun test ht =>
          Succ.bind (stmt_succ hr X.loopBody b true hc.loopBody (inLoop_loopBody X) hb hj) fun b' hb' =>
            Succ.bind hstep fun st hs => Succ.pure ⟨fun d _ => by
              show (test.check sret (d + 1) && (b'.check sret (d + 1 + 1) && st.check sret (d + 1))) = true
              rw [ht.1 _ _ (by omega), hb'.1 _ (depthOk_loopBody X d), hs.1]; rfl, by
              show test.binders ++ (b'.binders ++ st.binders) = _
              rw [ht.2.1, hb'.2.1, hs.2.1]; simp [Typed1.blockVars]; rfl, by
              show (test.jumpFree && (b'.jumpFree && st.jumpFree)) = true
              rw [ht.2.2, hb'.2.2, hs.2.2]; rfl⟩
    have hskip : Succ (pure Lc.Stmt.skip : LM Lc.Stmt) StOk := Succ.pure ⟨fun _ _ => rfl, rfl, rfl⟩
    have hskip' : Succ (pure Lc.Stmt.skip : LM Lc.Stmt)
        (fun r => (∀ r' d, 0 < d → r.check r' d = true) ∧ r.binders = [] ∧ r.jumpFree = true) :=
      Succ.pure ⟨fun _ _ _ => rfl, rfl, rfl⟩
    cases c with
    | some c =>
      simp only [Bool.and_eq_true] at hcc
      cases step with
      | some e => rw [stmt.eq_def]; exact key _ _ (succ_loopTest hc hcc.1 hcc.2) (succ_exprStmt hc hst)
      | none => rw [stmt.eq_def]; exact key _ _ (succ_loopTest hc hcc.1 hcc.2) hskip
    | none =>
      cases step with
      | some e => rw [stmt.eq_def]; exact key _ _ hskip' (succ_exprStmt hc hst)
      | none => rw [stmt.eq_def]; exact key _ _ hskip' hskip
  | X, .break, lp, _, hl, _, hj => by
    simp only [Typed1.jumps] at hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl hj).1
    rw [stmt, hn]
    exact Succ.pure ⟨fun d hd => by simpa [Lc.Stmt.check] using hd.1 n hn, by simp [Typed1.blockVars]; rfl, rfl⟩
  | X, .continue, lp, _, hl, _, hj => by
    simp only [Typed1.jumps] at hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl hj).2
    rw [stmt, hn]
    exact Succ.pure ⟨fun d hd => by simpa [Lc.Stmt.check] using hd.2 n hn, by simp [Typed1.blockVars]; rfl, rfl⟩
  | X, .ret (some e), _, hc, _, h, _ => by
    simp only [Typed1.stmt, Bool.and_eq_true, and_assoc, beq_iff_eq] at h
    obtain ⟨he, hs, hte⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    rw [stmt]
    refine Succ.bind (succ_sub' (rvalue_succ hc.E e he)) fun ⟨s, v⟩ ⟨hv, hst⟩ => Succ.pure ⟨fun d _ => ?_, ?_, ?_⟩
    · obtain ⟨v', rfl, hv'⟩ := hv τ (hte.trans hτ)
      show (s.check sret d && (some v'.1 == sret)) = true
      rw [hst.check, hv', hr.1 τ hτ]; simp
    · show s.binders ++ [] = _
      rw [hst.2.1]; simp [Typed1.blockVars]
    · show (s.jumpFree && true) = true
      rw [hst.2.2]; rfl
  | X, .ret none, _, _, _, h, _ => by
    simp only [Typed1.stmt] at h
    rw [stmt]
    exact Succ.pure ⟨fun d _ => by show (none == sret) = true; rw [hr.2 h]; rfl, by simp [Typed1.blockVars]; rfl, rfl⟩
  | X, .null, _, _, _, _, _ => by
    rw [stmt]; exact Succ.pure ⟨fun _ _ => rfl, by simp [Typed1.blockVars]; rfl, rfl⟩
  | _, (.switch _ _), _, _, _, h, _ => by simp [Typed1.stmt] at h
  | _, (.case _ _ _), _, _, _, h, _ => by simp [Typed1.stmt] at h
  | _, (.default _), _, _, _, h, _ => by simp [Typed1.stmt] at h
  | _, (.label _ _), _, _, _, h, _ => by simp [Typed1.stmt] at h
  | _, (.goto _), _, _, _, h, _ => by simp [Typed1.stmt] at h

theorem stmts_succ {Y : Typed1.Ctx} {ret : QualType} {sret : Option Sty} (hr : RetOk ret sret) :
    ∀ (X : SCtx) (ss : Array Ast.Stmt) (lp : Bool), SCompat X Y → InLoop X lp → Typed1.stmts Y ret ss = true →
      Typed1.jumpsArr lp ss = true →
      Succ (stmts X ss) (fun st => (∀ d, DepthOk X d → st.check sret d = true) ∧
        st.binders = (Typed1.blockVarsArr ss).filterMap X.E.slotOf ∧ st.jumpFree = true)
  | X, ⟨ss⟩, lp, hc, hl, h, hj => by
    rw [stmts]
    simp only [Typed1.stmts] at h
    simp only [Typed1.jumpsArr] at hj
    refine Succ.bind (stmtList_succ hr X ss lp hc hl h hj) fun l hl => Succ.pure ⟨fun d hd => ?_, ?_, ?_⟩
    · rw [seqList_check]; simp only [List.all_eq_true]; exact fun st hst => hl.1 st hst d hd
    · rw [seqList_binders, hl.2.1]; rfl
    · rw [seqList_jumpFree]; simp only [List.all_eq_true]; exact hl.2.2

theorem stmtList_succ {Y : Typed1.Ctx} {ret : QualType} {sret : Option Sty} (hr : RetOk ret sret) :
    ∀ (X : SCtx) (ss : List Ast.Stmt) (lp : Bool), SCompat X Y → InLoop X lp → Typed1.stmtList Y ret ss = true →
      Typed1.jumpsList lp ss = true →
      Succ (stmtList X ss) (fun l => (∀ st ∈ l, ∀ d, DepthOk X d → st.check sret d = true) ∧
        l.flatMap (·.binders) = (Typed1.blockVarsList ss).filterMap X.E.slotOf ∧ ∀ st ∈ l, st.jumpFree = true)
  | X, [], _, _, _, _, _ => by rw [stmtList]; exact Succ.pure ⟨by simp, by simp [Typed1.blockVarsList], by simp⟩
  | X, st :: ss, lp, hc, hl, h, hj => by
    simp only [Typed1.stmtList, Bool.and_eq_true] at h
    simp only [Typed1.jumpsList, Bool.and_eq_true] at hj
    rw [stmtList]
    exact Succ.bind (stmt_succ hr X st lp hc hl h.1 hj.1) fun s hs =>
      Succ.bind (stmtList_succ hr X ss lp hc hl h.2 hj.2) fun l hl =>
      Succ.pure ⟨by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hs.1) (fun hx => hl.1 x hx), by
        simp [Typed1.blockVarsList, hs.2.1, hl.2.1], by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hs.2.2) (fun hx => hl.2.2 x hx)⟩
end

end VerifiedCC.Proof.Lower
