/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Unit
import VerifiedCC.Proof.CStep.RetMem

/-!
# The statement invariant, statement by statement

What `GoodS` says of each statement form: its expressions are `GE` and
values (`NotLv`), and its statements are `GoodS`, in the scope they run
in. And the names in scope of a `GoodK` continuation are bound to blocks
of its scopes (`GoodKAt.bound`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {P : Program} {a : Act} {B : List String} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

/-! ### Continuations -/

theorem GoodKAt.bound : ∀ {B : List String} {k : Cont}, GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf → ∀ x ∈ B, ∃ b ∈ k.scopes, a.locals x = some b
  | _, .stop, h, _, _ => h.elim
  | _, .seq _ k, h, x, hx => GoodKAt.bound (k := k) h.2 x hx
  | _, .loopWhile _ _ k, h, x, hx => GoodKAt.bound (k := k) h.2 x hx
  | _, .initRest _ _ _ k, h, x, hx | _, .initSlots _ _ _ k, h, x, hx => GoodKAt.bound (k := k) h.2.2 x hx
  | _, .endBlock bs k, ⟨xs, B', rfl, hxs, hk⟩, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨b, hb, he⟩ := hxs x hx
      exact ⟨b, List.mem_append_left _ hb, he⟩
    · rcases hk with ⟨-, -, rfl, -⟩ | hk
      · cases hx
      obtain ⟨b, hb, he⟩ := GoodKAt.bound hk x hx
      exact ⟨b, List.mem_append_right _ hb, he⟩
  | _, .loopDo _ _ k, h, x, hx => GoodKAt.bound (k := k) h.2 x hx
  | _, .loopFor _ _ _ _ k, h, x, hx => GoodKAt.bound (k := k) h.2 x hx
  | _, .endSwitch k, h, x, hx => GoodKAt.bound (k := k) h x hx
  | _, .stmtExpr _ _ _ _ _ k, ⟨rfl, _, _, _, _, hk⟩, x, hx => by
    obtain ⟨b, hb, he⟩ := GoodKAt.bound hk x hx
    exact ⟨b, by simpa [Cont.scopes] using hb, he⟩

/-- `break` leaves the blocks of a continuation up to its nearest
enclosing loop or `switch` (C17 6.8.6.3p1-2): the rest
is a continuation of the same activation, for the names in scope there. -/
theorem GoodKAt.breakOut : ∀ {B : List String} {k k' : Cont} {bs : List BlockId}, GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf →
    k.breakOut = some (bs, k') → ∃ B', GoodKAt ⟨fl, vo, va, am, mem⟩ P a B' k' bf ∧ k.scopes = bs ++ k'.scopes
  | _, .stop, _, _, _, h => by simp [Cont.breakOut] at h
  | _, .seq _ k, _, _, hk, h => GoodKAt.breakOut (k := k) hk.2 h
  | _, .initRest _ _ _ k, _, _, hk, h | _, .initSlots _ _ _ k, _, _, hk, h => GoodKAt.breakOut (k := k) hk.2.2 h
  | _, .endBlock bs₀ k, k', bs, ⟨xs, B', rfl, _, hk⟩, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs', k''⟩, h', rfl, rfl⟩ := h
    rcases hk with ⟨rfl, -⟩ | hk
    · simp [Cont.breakOut] at h'
    obtain ⟨B'', hk', hsc⟩ := GoodKAt.breakOut hk h'
    exact ⟨B'', hk', by simp [Cont.scopes, hsc]⟩
  | B, .loopWhile _ _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk.2, by simp [Cont.scopes]⟩
  | B, .loopDo _ _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk.2, by simp [Cont.scopes]⟩
  | B, .loopFor _ _ _ _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk.2, by simp [Cont.scopes]⟩
  | B, .endSwitch k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk, by simp [Cont.scopes]⟩
  | _, .stmtExpr _ _ _ _ _ k, k', bs, ⟨rfl, _, _, _, _, hk⟩, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs', k''⟩, h', rfl, rfl⟩ := h
    obtain ⟨B'', hk', hsc⟩ := GoodKAt.breakOut hk h'
    exact ⟨B'', hk', by simp [Cont.scopes, hsc]⟩

/-- `continue` leaves the blocks of a continuation up to its loop, which
it continues. -/
theorem GoodKAt.continueAt : ∀ {B : List String} {k k' : Cont} {bs : List BlockId}, GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf →
    k.continueAt = some (bs, k') → ∃ B', GoodKAt ⟨fl, vo, va, am, mem⟩ P a B' k' bf ∧ k.scopes = bs ++ k'.scopes
  | _, .stop, _, _, _, h => by simp [Cont.continueAt] at h
  | _, .seq _ k, _, _, hk, h => GoodKAt.continueAt (k := k) hk.2 h
  | _, .initRest _ _ _ k, _, _, hk, h | _, .initSlots _ _ _ k, _, _, hk, h => GoodKAt.continueAt (k := k) hk.2.2 h
  | _, .endBlock bs₀ k, k', bs, ⟨xs, B', rfl, _, hk⟩, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs', k''⟩, h', rfl, rfl⟩ := h
    rcases hk with ⟨rfl, -⟩ | hk
    · simp [Cont.continueAt] at h'
    obtain ⟨B'', hk', hsc⟩ := GoodKAt.continueAt hk h'
    exact ⟨B'', hk', by simp [Cont.scopes, hsc]⟩
  | B, .loopWhile _ _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk, by simp⟩
  | B, .loopDo _ _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk, by simp⟩
  | B, .loopFor _ _ _ _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B, hk, by simp⟩
  | _, .endSwitch k, _, _, hk, h => GoodKAt.continueAt (k := k) hk h
  | _, .stmtExpr _ _ _ _ _ k, k', bs, ⟨rfl, _, _, _, _, hk⟩, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs', k''⟩, h', rfl, rfl⟩ := h
    obtain ⟨B'', hk', hsc⟩ := GoodKAt.continueAt hk h'
    exact ⟨B'', hk', by simp [Cont.scopes, hsc]⟩

/-- A string literal of unit `u` has its block (`Linked.strBlock`). -/
theorem strBlock_isSome {u : Nat} (hP : L.units[u]? = some P) {s : String}
    (hs : P.strings.any (·.symbol == s) = true) : (L.strBlock u s).isSome := by
  obtain ⟨d, hd, hds⟩ := List.any_eq_true.1 (Array.any_toList ▸ hs)
  unfold Linked.strBlock
  rw [Option.isSome_map, List.findIdx?_isSome, List.any_eq_true]
  refine ⟨(u, d), ?_, by simpa using hds⟩
  unfold Linked.strs
  exact List.mem_flatMap.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, List.mem_map.2 ⟨d, hd, rfl⟩⟩

/-- The context of the expression induction, at a continuation. -/
theorem sctx (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hP : L.units[a.unit]? = some P) {k : Cont} (hk : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf) : SCtx L a P B :=
  ⟨hU.target, fun x hx => by obtain ⟨b, -, he⟩ := hk.bound x hx; simp [he],
    fun _ hd hu => resolve_of_used hP hd hu, fun _ hs => strBlock_isSome hP hs, by simp [Linked.comps, hP], by simp [Linked.enums, hP]⟩

/-! ### Lists of statements -/

theorem stmtList_mem {X : Typed.Ctx} {ret : QualType} :
    ∀ {ss : List Stmt}, Typed.stmtList X ret ss fl va vo am bf mem = true → ∀ s ∈ ss, Typed.stmt X ret s fl va vo am bf mem = true
  | [], _, _, hs => by cases hs
  | s :: ss, h, x, hx => by
    simp only [Typed.stmtList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact stmtList_mem h.2 x hx

/-- A statement with the typing facts allocates no variable length array
(`Typed` refuses `vlaAlloc` without its `vla` flag, and at `va` the
guard excludes it, `Stmt.hasVlaStore`), so `scSL` adds no name after
it. -/
theorem vlaAllocs_of_stmt {X : Typed.Ctx} {ret : QualType} :
    ∀ {s : Stmt}, Typed.stmt X ret s fl va vo am bf mem = true → (va = true → Stmt.hasVlaStore s = false) → Typed.vlaAllocs s = []
  | .vlaAlloc .., h, hv => by cases va <;> cases fl <;> simp [Typed.stmt, Stmt.hasVlaStore] at h hv
  | .case _ _ s, h, hv | .default s, h, hv | .label _ s, h, hv => by
    simp only [Typed.vlaAllocs]; exact vlaAllocs_of_stmt (by simpa [Typed.stmt] using h) (by simpa [Stmt.hasVlaStore] using hv)
  | .expr _, _, _ | .init .., _, _ | .block .., _, _ | .ite .., _, _ | .while .., _, _ | .doWhile .., _, _ | .for .., _, _
  | .break, _, _ | .continue, _, _ | .ret _, _, _ | .null, _, _ | .switch .., _, _ | .goto _, _, _ | .computedGoto _, _, _
  | .vlaBound .., _, _ | .vlaFree _, _, _ | .vlaExit .., _, _ | .vmDecl _, _, _ | .vmStatic .., _, _ | .asm .., _, _
  | .pragma _, _, _ => rfl

theorem scSL_mem {X : Typed.Ctx} {ret : QualType} :
    ∀ {ss : List Stmt}, Typed.stmtList X ret ss fl va vo am bf mem = true → (va = true → Stmt.listVlaStore ss = false) →
      scSL X.P.enums B ss = true → ∀ s ∈ ss, scS X.P.enums B s = true
  | [], _, _, _, _, hs => by cases hs
  | s :: ss, ht, hv, h, x, hx => by
    simp only [Typed.stmtList, Bool.and_eq_true] at ht
    simp only [Stmt.listVlaStore, Bool.or_eq_false_iff] at hv
    simp only [scSL, Bool.and_eq_true, vlaAllocs_of_stmt ht.1 (fun h => (hv h).1), List.nil_append] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact scSL_mem ht.2 (fun h => (hv h).2) h.2 x hx

/-- The general form of `scSL_mem`: a statement of a list is scoped in
the scope the list accumulates over the statements before it (each
one's variable length arrays, `Typed.vlaAllocs`). -/
theorem scSL_mem_prefix {es : Array EnumInfo} : ∀ {B : List String} {l₁ : List Stmt} {s : Stmt} {l₂ : List Stmt},
    scSL es B (l₁ ++ s :: l₂) = true → scS es (l₁.foldl (fun B s => Typed.vlaAllocs s ++ B) B) s = true
  | _, [], _, _, h => by
    simp only [List.nil_append, scSL, Bool.and_eq_true] at h; exact h.1
  | B, x :: l₁, s, l₂, h => by
    simp only [List.cons_append, scSL, Bool.and_eq_true] at h
    exact scSL_mem_prefix (B := Typed.vlaAllocs x ++ B) (l₁ := l₁) (s := s) (l₂ := l₂) h.2

theorem blockVarsList_mem : ∀ {ss : List Stmt} {s : Stmt}, s ∈ ss →
    ∃ l₁ l₂, Typed.blockVarsList ss = l₁ ++ Typed.blockVars s ++ l₂
  | [], _, hs => by cases hs
  | x :: ss, s, hs => by
    simp only [Typed.blockVarsList]
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨[], Typed.blockVarsList ss, by simp⟩
    · obtain ⟨l₁, l₂, h⟩ := blockVarsList_mem hs
      exact ⟨Typed.blockVars x ++ l₁, l₂, by rw [h]; simp⟩

theorem stmtListRefs_mem : ∀ {ss : List Stmt} {s : Stmt}, s ∈ ss → ∀ r ∈ stmtRefs s, r ∈ stmtListRefs ss
  | [], _, hs => by cases hs
  | x :: ss, s, hs => by
    intro r hr
    simp only [stmtListRefs]
    rcases List.mem_cons.1 hs with rfl | hs
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (stmtListRefs_mem hs r hr)

theorem gotoNamesList_mem : ∀ {ss : List Stmt} {s : Stmt}, s ∈ ss →
    ∀ l ∈ Typed.gotoNames s, l ∈ Typed.gotoNamesList ss
  | [], _, hs => by cases hs
  | x :: ss, s, hs => by
    intro l hl
    simp only [Typed.gotoNamesList]
    rcases List.mem_cons.1 hs with rfl | hs
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (gotoNamesList_mem hs l hl)

theorem stepListRefs_mem : ∀ {st : List InitStep} {s : InitStep}, s ∈ st → ∀ r ∈ stepRefs s, r ∈ stepListRefs st
  | [], _, hs => by cases hs
  | x :: st, s, hs => by
    intro r hr
    rcases List.mem_cons.1 hs with rfl | hs
    · cases s with
      | store _ e => simp only [stepListRefs]; exact List.mem_append_left _ hr
      | zero _ => cases hr
      | string _ _ _ => cases hr
    · have := stepListRefs_mem hs r hr
      cases x <;> simp only [stepListRefs] <;> first | exact this | exact List.mem_append_right _ this

/-! ### Statement forms -/

/-- A typed expression statement (no statement expression) is a typed
expression or, at `va := false`, a memory statement (`Typed.memStmt`).
Stated as an implication that does not restate `Typed.stmt`'s clause, so
that it holds whatever `mem` (the `mem`-specific fact of `Lower`, at
`mem := false`, is `Lower.typed_stmt_expr_noMem`). -/
theorem typed_stmt_expr_none {X : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {vo : Bool}
    (hn : Stmt.voidStmtExpr? (.expr e) = none) (h : Typed.stmt X ret (.expr e) fl va vo am bf mem = true) :
    Typed.expr X e fl va vo am bf = true ∨ (va = false ∧ Typed.memStmt X e fl vo am bf = true) := by
  rw [Typed.stmt] at h
  split at h
  · next hv => rw [hn] at hv; cases hv
  · cases hx : Typed.expr X e fl va vo am bf
    · rw [hx] at h
      refine .inr ⟨?_, ?_⟩ <;> cases va <;> simp_all
    · exact .inl rfl

/-- A typed expression statement that is not a memory statement
(`Typed.memStmt`) is a typed expression. -/
theorem typed_stmt_expr_of {X : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {vo : Bool}
    (hn : Stmt.voidStmtExpr? (.expr e) = none) (hm : Typed.memStmt X e fl vo am bf = false)
    (h : Typed.stmt X ret (.expr e) fl va vo am bf mem = true) : Typed.expr X e fl va vo am bf = true := by
  rcases typed_stmt_expr_none hn h with h | ⟨-, h⟩
  · exact h
  · rw [hm] at h; cases h

theorem typed_stmt_expr_some {X : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {body : Array Stmt} {vo : Bool}
    (hn : Stmt.voidStmtExpr? (.expr e) = some body) :
    Typed.stmt X ret (.expr e) fl va vo am bf mem = (seStmtsOk body && Typed.stmts X ret body fl va vo am bf mem) := by
  rw [Typed.stmt]; split <;> simp_all

theorem scS_expr_none {es : Array EnumInfo} {B : List String} {e : Ast.Expr} (hn : Stmt.voidStmtExpr? (.expr e) = none) :
    scS es B (.expr e) = scE es B e := by
  rw [scS]; split <;> simp_all

theorem scS_expr_some {es : Array EnumInfo} {B : List String} {e : Ast.Expr} {body : Array Stmt}
    (hn : Stmt.voidStmtExpr? (.expr e) = some body) : scS es B (.expr e) = scSs es B body := by
  rw [scS]; split <;> simp_all

theorem GoodSAt.expr {e : Ast.Expr} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.expr e) bf) (hn : Stmt.voidStmtExpr? (.expr e) = none)
    (hm : Typed.memStmt (ctxOf P a) e fl vo am bf = false) :
    Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P := by
  obtain ⟨h₁, h₂, -, -, h₅, -⟩ := h
  replace h₁ := vlaFree_typed h₁
  exact ⟨typed_stmt_expr_of hn hm h₁, by rwa [scS_expr_none hn] at h₂, by simpa [stmtRefs] using h₅⟩

/-- The scoping and globals of a good expression statement's expression. -/
theorem GoodSAt.exprMem' {e : Ast.Expr} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.expr e) bf) (hn : Stmt.voidStmtExpr? (.expr e) = none) :
    scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P := by
  obtain ⟨-, h₂, -, -, h₅, -⟩ := h
  exact ⟨by rwa [scS_expr_none hn] at h₂, by simpa [stmtRefs] using h₅⟩

/-- A good expression statement whose expression is not typed as an
expression is a memory statement (`Typed.memStmt`), at `va := false`. -/
theorem GoodSAt.exprMem {e : Ast.Expr} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.expr e) bf) (hn : Stmt.voidStmtExpr? (.expr e) = none)
    (hx : Typed.expr (ctxOf P a) e fl va vo am bf = false) :
    va = false ∧ Typed.memStmt (ctxOf P a) e fl vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P := by
  obtain ⟨h₁, h₂, -, -, h₅, -⟩ := h
  replace h₁ := vlaFree_typed h₁
  rcases typed_stmt_expr_none hn h₁ with h | ⟨hv, h⟩
  · rw [hx] at h; cases h
  · exact ⟨hv, h, by rwa [scS_expr_none hn] at h₂, by simpa [stmtRefs] using h₅⟩

theorem GoodSAt.ret {e : Ast.Expr} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.ret (some e)) bf)
    (hr : ∀ c, a.fn.type.ret.ty ≠ .composite c) :
    Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P := by
  obtain ⟨h₁, h₂, -, -, h₅, -⟩ := h
  replace h₁ := vlaFree_typed h₁
  cases fl <;> cases vo <;> (
    simp only [Typed.stmt, C.typed_retMem_of_notComp hr, Bool.or_false, Bool.and_eq_true] at h₁
    exact ⟨h₁.1.1, by simpa [scS] using h₂, by simpa [stmtRefs, optRefs] using h₅⟩)

/-- Inversion at a `.composite` result: a good `return e;` returns a
local `x` of the result type that is not volatile, in scope. Its typing
is `Typed.retMem`, the only typing of such a return (no slice type is a
structure or union), which admits a supported memory-result structure.
-/
theorem GoodSAt.retMem {e : Ast.Expr} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.ret (some e)) bf) {cc : CompositeId}
    (hr : a.fn.type.ret.ty = .composite cc) :
    ∃ x xt xc xl cf fe rp t tc tl, e = .mk (.conv .lvalue (.mk (.var (.local x)) xt xc xl) cf fe rp) t tc tl ∧
      xt.ty = a.fn.type.ret.ty ∧ xt.quals.volatile = false ∧ x ∈ B := by
  obtain ⟨h₁, h₂, -, -, -, -⟩ := h
  replace h₁ := vlaFree_typed h₁
  have hs : ∀ q : QualType, q.ty = .composite cc → Slice.QualType.slice? (ctxOf P a).P.enums q = none ∧
      Slice.QualType.sliceV? (ctxOf P a).P.enums q = none ∧ Slice.QualType.flt? q = none := by
    rintro ⟨t, q, w⟩ hq
    simp only [QualType.ty] at hq; subst hq
    simp [Slice.QualType.slice?, Slice.CType.slice?, Slice.QualType.sliceV?, Slice.CType.sliceV?,
      Slice.QualType.flt?]
  replace hs := hs _ hr
  have hm : Typed.retMem (ctxOf P a) a.fn.type.ret e = true := by
    cases fl <;> cases vo <;> simpa [Typed.stmt, hs.1, hs.2.1, hs.2.2] using h₁
  simp only [scS] at h₂
  unfold Typed.retMem at hm
  split at hm
  · rename_i x xt xc xl cf fe rp t tc tl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
    simp only [scE, scN, Bool.and_eq_true, decide_eq_true_eq] at h₂
    exact ⟨x, xt, xc, xl, cf, fe, rp, t, tc, tl, rfl, hm.1.2, hm.1.1.2, h₂.2⟩
  · cases hm

theorem GoodSAt.ite {c : Ast.Expr} {t e : Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.ite c t e) bf) :
    (Typed.expr (ctxOf P a) c fl va vo am bf = true ∧ scE P.enums B c = true ∧ ∀ s ∈ exprRefs c, s ∈ usedSyms P) ∧
      GoodSAt ⟨fl, vo, va, am, mem⟩ P a B t bf ∧ GoodSAt ⟨fl, vo, va, am, mem⟩ P a B e bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  simp only [Stmt.hasVlaStore, Bool.or_eq_false_iff] at hv
  cases fl <;> (
    simp only [Typed.stmt, Bool.and_eq_true] at h₁
    simp only [scS, Bool.and_eq_true] at h₂
    simp only [Typed.blockVars] at h₃ h₄
    simp only [stmtRefs, List.mem_append] at h₅
    simp only [Typed.gotoNames, List.mem_append] at h₆
    obtain ⟨hn₁, hn₂, -⟩ := List.nodup_append.1 h₄
    exact ⟨⟨h₁.1.1.1, h₂.1.1, fun s hs => h₅ s (.inl (.inl hs))⟩,
      ⟨vlaFree_mk (fun h => (hv h).1.2) h₁.1.2, h₂.1.2, fun x hx => h₃ x (List.mem_append_left _ hx), hn₁, fun s hs => h₅ s (.inl (.inr hs)),
        fun l hl => h₆ l (.inl hl)⟩,
      ⟨vlaFree_mk (fun h => (hv h).2) h₁.2, h₂.2, fun x hx => h₃ x (List.mem_append_right _ hx), hn₂, fun s hs => h₅ s (.inr hs),
        fun l hl => h₆ l (.inr hl)⟩⟩)

theorem GoodSAt.while {c : Ast.Expr} {b : Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.while c b) bf) :
    (Typed.expr (ctxOf P a) c fl va vo am bf = true ∧ scE P.enums B c = true ∧ ∀ s ∈ exprRefs c, s ∈ usedSyms P) ∧ GoodSAt ⟨fl, vo, va, am, mem⟩ P a B b bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  simp only [Stmt.hasVlaStore, Bool.or_eq_false_iff] at hv
  cases fl <;> (
    simp only [Typed.stmt, Bool.and_eq_true] at h₁
    simp only [scS, Bool.and_eq_true] at h₂
    simp only [Typed.blockVars] at h₃ h₄
    simp only [stmtRefs, List.mem_append] at h₅
    simp only [Typed.gotoNames] at h₆
    exact ⟨⟨h₁.1.1, h₂.1, fun s hs => h₅ s (.inl hs)⟩, ⟨vlaFree_mk (fun h => (hv h).2) h₁.2, h₂.2, h₃, h₄, fun s hs => h₅ s (.inr hs), h₆⟩⟩)

theorem GoodSAt.doWhile {c : Ast.Expr} {b : Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.doWhile b c) bf) :
    (Typed.expr (ctxOf P a) c fl va vo am bf = true ∧ scE P.enums B c = true ∧ ∀ s ∈ exprRefs c, s ∈ usedSyms P) ∧ GoodSAt ⟨fl, vo, va, am, mem⟩ P a B b bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  simp only [Stmt.hasVlaStore, Bool.or_eq_false_iff] at hv
  cases fl <;> (
    simp only [Typed.stmt, Bool.and_eq_true] at h₁
    simp only [scS, Bool.and_eq_true] at h₂
    simp only [Typed.blockVars] at h₃ h₄
    simp only [stmtRefs, List.mem_append] at h₅
    simp only [Typed.gotoNames] at h₆
    exact ⟨⟨h₁.1.1, h₂.1, fun s hs => h₅ s (.inr hs)⟩, ⟨vlaFree_mk (fun h => (hv h).1) h₁.2, h₂.2, h₃, h₄, fun s hs => h₅ s (.inl hs), h₆⟩⟩)

theorem typed_stmt_for_false {X : Typed.Ctx} {ret : QualType} {c st : Option Ast.Expr} {b : Stmt} {i : ForInit}
    {vo : Bool} :
    Typed.stmt X ret (.for c st b i) false va vo am bf mem =
      ((match c with
        | some c => Typed.expr X c false va vo am bf && Typed.isScalar X.P.enums c vo
        | none => true) &&
      (match st with
        | some e => Typed.expr X e false va vo am bf
        | none => true) && Typed.stmt X ret b false va vo am bf mem) := by
  cases c <;> cases st <;> simp [Typed.stmt]

theorem typed_stmt_for_true {X : Typed.Ctx} {ret : QualType} {c st : Option Ast.Expr} {b : Stmt} {i : ForInit}
    {vo : Bool} :
    Typed.stmt X ret (.for c st b i) true va vo am bf mem =
      ((match c with
        | some c => Typed.expr X c true va vo am bf && (Typed.isScalar X.P.enums c vo || Typed.isFlt c)
        | none => true) &&
      (match st with
        | some e => Typed.expr X e true va vo am bf
        | none => true) && Typed.stmt X ret b true va vo am bf mem) := by
  cases c <;> cases st <;> simp [Typed.stmt]

theorem scS_for {es : Array EnumInfo} {B : List String} {c st : Option Ast.Expr} {b : Stmt} {i : ForInit} :
    scS es B (.for c st b i) =
      ((match c with
        | some c => scE es B c
        | none => true) &&
      (match st with
        | some e => scE es B e
        | none => true) && scS es B b) := by
  cases c <;> cases st <;> simp [scS]

theorem GoodSAt.for {c st : Option Ast.Expr} {b : Stmt} {i : ForInit} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.for c st b i) bf) :
    (∀ e, c = some e → Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P) ∧
      (∀ e, st = some e → Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P) ∧
      GoodSAt ⟨fl, vo, va, am, mem⟩ P a B b bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  simp only [Stmt.hasVlaStore, Bool.or_eq_false_iff] at hv
  cases fl <;> (
    first | rw [typed_stmt_for_false] at h₁ | rw [typed_stmt_for_true] at h₁
    simp only [Bool.and_eq_true] at h₁
    rw [scS_for] at h₂; simp only [Bool.and_eq_true] at h₂
    simp only [Typed.blockVars] at h₃ h₄
    simp only [stmtRefs, List.mem_append] at h₅
    simp only [Typed.gotoNames] at h₆
    obtain ⟨⟨hc₁, hs₁⟩, hb₁⟩ := h₁
    obtain ⟨⟨hc₂, hs₂⟩, hb₂⟩ := h₂
    refine ⟨fun e he => ?_, fun e he => ?_, ⟨vlaFree_mk (fun h => (hv h).2) hb₁, hb₂, h₃, h₄, fun s hs => h₅ s (.inr hs), h₆⟩⟩
    · subst he
      simp only [Bool.and_eq_true] at hc₁
      exact ⟨hc₁.1, hc₂, fun s hs => h₅ s (.inl (.inl (by simpa [optRefs] using hs)))⟩
    · subst he
      exact ⟨hs₁, hs₂, fun s hs => h₅ s (.inl (.inr (by simpa [optRefs] using hs)))⟩)

theorem GoodSAt.block {xs : Array String} {body : Array Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.block xs body) bf) :
    (∀ x ∈ xs.toList, x ∉ B) ∧ (∀ x ∈ xs.toList, ((ctxOf P a).varTy x).isSome) ∧
      ∀ s ∈ body.toList, GoodSAt ⟨fl, vo, va, am, mem⟩ P a (xs.toList ++ B) s bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  obtain ⟨ss⟩ := body
  simp only [Stmt.hasVlaStore, Stmt.arrVlaStore] at hv
  simp only [Typed.stmt, Typed.stmts, Bool.and_eq_true, List.all_eq_true] at h₁
  simp only [scS, scSs] at h₂
  simp only [Typed.blockVars, Typed.blockVarsArr] at h₃ h₄
  simp only [stmtRefs, stmtArrRefs] at h₅
  simp only [Typed.gotoNames, Typed.gotoNamesArr] at h₆
  refine ⟨fun x hx => h₃ x (List.mem_append_left _ hx), h₁.1, fun s hs => ?_⟩
  obtain ⟨l₁, l₂, hl⟩ := blockVarsList_mem hs
  rw [hl] at h₃ h₄
  have hnd : (Typed.blockVars s).Nodup := by
    have := (List.nodup_append.1 h₄).2.1
    exact (List.nodup_append.1 (List.nodup_append.1 this).1).2.1
  refine ⟨vlaFree_mk (fun h => Stmt.listVlaStore_mem (hv h) s hs) (stmtList_mem h₁.2 s hs),
    scSL_mem h₁.2 hv h₂ s hs, fun x hx hxB => ?_, hnd,
    fun r hr => h₅ r (stmtListRefs_mem hs r hr), fun l hl => h₆ l (gotoNamesList_mem hs l hl)⟩
  have hx' : x ∈ l₁ ++ Typed.blockVars s ++ l₂ := List.mem_append_left _ (List.mem_append_right _ hx)
  rcases List.mem_append.1 hxB with hxB | hxB
  · exact (List.nodup_append.1 h₄).2.2 x hxB x hx' rfl
  · exact h₃ x (List.mem_append_right _ hx') hxB

theorem GoodSAt.block_nodup {xs : Array String} {body : Array Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.block xs body) bf) :
    xs.toList.Nodup := by
  obtain ⟨-, -, -, h₄, -⟩ := h
  obtain ⟨ss⟩ := body
  simp only [Typed.blockVars, Typed.blockVarsArr] at h₄
  exact (List.nodup_append.1 h₄).1

theorem GoodSAt.init {x : String} {steps : Array InitStep} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.init x steps) bf) :
    x ∈ B ∧ ∃ ty, (ctxOf P a).varTy x = some ty ∧ ∀ st ∈ steps.toList, GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty st bf := by
  obtain ⟨h₁, h₂, -, -, h₅, -⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  simp only [scS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h₂
  simp only [Typed.stmt] at h₁
  split at h₁
  · rename_i ty hty
    simp only [List.all_eq_true] at h₁
    obtain ⟨st⟩ := steps
    simp only [stmtRefs, stepArrRefs] at h₅
    simp only [Stmt.hasVlaStore, Expr.stepsVlaStore] at hv
    exact ⟨h₂.1, ty, hty, fun s hs => ⟨vlaFree_mk (fun h => Expr.stepListVlaStore_mem (hv h) s hs) (h₁ s (List.mem_append_right _ hs)), h₂.2 s hs, fun r hr => h₅ r (stepListRefs_mem hs r hr)⟩⟩
  · cases h₁

theorem GoodSAt.switch {e : Ast.Expr} {b : Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.switch e b) bf) :
    (Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P) ∧ GoodSAt ⟨fl, vo, va, am, mem⟩ P a B b bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hv := vlaFree_store h₁; replace h₁ := vlaFree_typed h₁
  simp only [Stmt.hasVlaStore, Bool.or_eq_false_iff] at hv
  simp only [Typed.stmt, Bool.and_eq_true] at h₁
  simp only [scS, Bool.and_eq_true] at h₂
  simp only [Typed.blockVars] at h₃ h₄
  simp only [stmtRefs, List.mem_append] at h₅
  simp only [Typed.gotoNames] at h₆
  exact ⟨⟨h₁.1.1.1, h₂.1, fun s hs => h₅ s (.inl hs)⟩, ⟨vlaFree_mk (fun h => (hv h).2) h₁.1.2, h₂.2, h₃, h₄, fun s hs => h₅ s (.inr hs), h₆⟩⟩

/-- A `case` or `default` label's statement. -/
theorem GoodSAt.label {s t : Stmt} {lo hi : Int} {l : String}
    (hl : s = .case lo hi t ∨ s = .default t ∨ s = .label l t) (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B s bf) : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B t bf := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  rcases hl with rfl | rfl | rfl <;>
  · simp only [Typed.stmt, Stmt.hasVlaStore, scS, Typed.blockVars, stmtRefs, Typed.gotoNames] at h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- `GoodS` depends on the activation only through its function. -/
theorem GoodSAt.congr {a' : Act} {s : Stmt} (hb : a'.body = a.body) (hf : a'.fn = a.fn) (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B s bf) :
    GoodSAt ⟨fl, vo, va, am, mem⟩ P a' B s bf := by
  unfold GoodSAt ctxOf at *; rw [hb, hf]; exact h

theorem GoodStepAt.congr {a' : Act} {ty : QualType} {st : InitStep} (hb : a'.body = a.body) (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty st bf) :
    GoodStepAt ⟨fl, vo, va, am, mem⟩ P a' B ty st bf := by
  unfold GoodStepAt ctxOf at *; rw [hb]; exact h

theorem GoodSlotAt.congr {a' : Act} {ty : QualType} {sl : InitSlot} (hb : a'.body = a.body) (h : GoodSlotAt ⟨fl, vo, va, am, mem⟩ P a B ty sl bf) :
    GoodSlotAt ⟨fl, vo, va, am, mem⟩ P a' B ty sl bf := by
  cases sl <;> exact GoodStepAt.congr hb h

/-- `GoodK` depends on the activation only through its function, its
variadic areas (`Act.va`) and the bindings of the names in scope. -/
theorem GoodKAt.congr {a' : Act} (hb : a'.body = a.body) (hf : a'.fn = a.fn) (hv : a'.va = a.va) :
    ∀ {B : List String} {k : Cont}, (∀ x ∈ B, a'.locals x = a.locals x) → GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf → GoodKAt ⟨fl, vo, va, am, mem⟩ P a' B k bf
  | _, .stop, _, h => h
  | _, .seq _ k, hl, h => ⟨fun s hs => (h.1 s hs).congr hb hf, GoodKAt.congr hb hf hv (k := k) hl h.2⟩
  | _, .loopWhile _ _ k, hl, h => ⟨h.1.congr hb hf, GoodKAt.congr hb hf hv (k := k) hl h.2⟩
  | _, .initRest _ _ _ k, hl, ⟨h₁, ⟨x, lv, hx, hxb, hlv, hty⟩, h₃⟩ =>
    ⟨fun st hs => (h₁ st hs).congr hb, ⟨x, lv, hx, (hl x hx).trans hxb,
      by unfold Act.localVar at *; rw [hb]; exact hlv, hty⟩, GoodKAt.congr hb hf hv (k := k) hl h₃⟩
  | _, .initSlots _ _ _ k, hl, ⟨h₁, ⟨x, lv, hx, hxb, hlv, hty⟩, h₃⟩ =>
    ⟨fun sl hs => (h₁ sl hs).congr hb, ⟨x, lv, hx, (hl x hx).trans hxb,
      by unfold Act.localVar at *; rw [hb]; exact hlv, hty⟩, GoodKAt.congr hb hf hv (k := k) hl h₃⟩
  | _, .endBlock bs k, hl, ⟨xs, B', he, hxs, hk⟩ => by
    subst he
    exact ⟨xs, B', rfl, fun x hx => by rw [hl x (List.mem_append_left _ hx)]; exact hxs x hx,
      hk.imp (fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, by rw [hb]; exact h₂, h₃, fun b hb' => by
          rcases h₄ b hb' with ⟨x, hx, he⟩ | hva
          · exact .inl ⟨x, hx, by rw [hl x (List.mem_append_left _ hx)]; exact he⟩
          · exact .inr (by unfold vaBlocks at *; rw [hv]; exact hva)⟩)
        (GoodKAt.congr hb hf hv (k := k) (fun x hx => hl x (List.mem_append_right _ hx)))⟩
  | _, .loopDo _ _ k, hl, h => ⟨h.1.congr hb hf, GoodKAt.congr hb hf hv (k := k) hl h.2⟩
  | _, .loopFor _ _ _ _ k, hl, h => ⟨h.1.congr hb hf, GoodKAt.congr hb hf hv (k := k) hl h.2⟩
  | _, .endSwitch k, hl, h => GoodKAt.congr hb hf hv (k := k) hl h
  | _, .stmtExpr _ _ _ _ _ k, hl, ⟨h₁, h₂, h₃, h₄, h₅, hk⟩ => ⟨h₁, h₂, h₃, h₄, h₅, GoodKAt.congr hb hf hv (k := k) hl hk⟩

theorem GoodCAt.congr {a' : Act} {c : ExprCont} (hb : a'.body = a.body) (hf : a'.fn = a.fn)
    (hu : a'.unit = a.unit) (hl : ∀ x ∈ B, a'.locals x = a.locals x) (hr : a'.resDest = a.resDest) (h : GoodCAt ⟨fl, vo, va, am, mem⟩ L P a B c bf) :
    GoodCAt ⟨fl, vo, va, am, mem⟩ L P a' B c bf := by
  induction c with
  | tmps _ c ih => exact ⟨ih h.1, h.2⟩
  | ret => exact hr.trans h
  | ite => exact ⟨h.1.congr hb hf, h.2.congr hb hf⟩
  | whileCond | doCond | forCond | forStep | switchCond => exact GoodSAt.congr hb hf h
  | initHold =>
    obtain ⟨h₁, h₂, x, lv, hx, hxb, hlv, hty⟩ := h
    exact ⟨fun sl hs => (h₁ sl hs).congr hb, h₂.congr hb, x, lv, hx, (hl x hx).trans hxb,
      by unfold Act.localVar at *; rw [hb]; exact hlv, hty⟩
  | init =>
    obtain ⟨h₁, h₂, x, lv, path, hx, hxb, hlv, hsub⟩ := h
    exact ⟨hu ▸ h₁, h₂, x, lv, path, hx, (hl x hx).trans hxb, by unfold Act.localVar at *; rw [hb]; exact hlv, hsub⟩
  | vlaBound =>
    obtain ⟨h₀, h₁, x, lv, hx, hxb, hlv, hty, hal⟩ := h
    exact ⟨h₀, h₁, x, lv, hx, (hl x hx).trans hxb, by unfold Act.localVar at *; rw [hb]; exact hlv, hty, hu ▸ hal⟩
  | _ => exact h

/-! ### Variables of the activation -/

theorem varTy_localVar {P : Program} {a : Act} {x : String} {ty : QualType} (h : (ctxOf P a).varTy x = some ty) :
    ∃ lv, a.localVar x = some lv ∧ lv.type = ty := by
  unfold Typed.Ctx.varTy ctxOf at h
  obtain ⟨lv, hlv, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨lv, hlv, rfl⟩

/-- No initialiser of the intake is a single expression for a whole
structure or union (`wholeInit`): a store's value has a slice type. -/
theorem wholeInit_false {P : Program} {a : Act} {B : List String} {ty : QualType} {steps : Array InitStep}
    (hc : holdsComp ty.ty = true) (h : ∀ st ∈ steps.toList, GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty st bf) : wholeInit steps = false := by
  unfold wholeInit
  split
  · rename_i path e heq
    cases hp : path.isEmpty
    · rfl
    · have hg := vlaFree_typed (h _ (by rw [heq]; exact List.mem_singleton_self _)).1
      have hp' : path.toList = [] := by simpa using hp
      have hs : Slice.QualType.slice? (ctxOf P a).P.enums ty = none := by
        obtain ⟨t, q, w⟩ := ty
        simp only [Slice.QualType.slice?]
        split
        · change holdsComp t = true at hc
          cases t with
          | composite => rfl
          | array e n =>
            obtain ⟨te, _, _⟩ := e
            cases te <;> first | rfl | simp [holdsComp] at hc
          | _ => simp [holdsComp] at hc
        · rfl
      have hf : Slice.QualType.flt? ty = none := by
        obtain ⟨t, q, w⟩ := ty
        change holdsComp t = true at hc
        cases t with
        | float k => simp [holdsComp] at hc
        | _ => rfl
      have hsV : Slice.QualType.sliceV? (ctxOf P a).P.enums ty = none := by
        obtain ⟨t, q, w⟩ := ty
        change holdsComp t = true at hc
        simp only [Slice.QualType.sliceV?]
        split
        · cases t with
          | composite => rfl
          | array => rfl
          | _ => simp [holdsComp] at hc
        · rfl
      have hvm : Slice.QualType.vmSlice? (ctxOf P a).P.enums ty = none := by
        obtain ⟨t, q, w⟩ := ty
        change holdsComp t = true at hc
        simp only [Slice.QualType.vmSlice?]
        split
        · cases t with
          | composite => rfl
          | array => rfl
          | _ => simp [holdsComp] at hc
        · rfl
      -- A whole structure or union is no `_Atomic` type: its non-atomic
      -- view (`Typed.atomView`) is itself.
      have hab : Typed.atomBase ty = ty := by
        obtain ⟨t, q, w⟩ := ty
        change holdsComp t = true at hc
        cases t <;> first | rfl | simp [holdsComp] at hc
      cases fl <;> cases vo <;> cases va <;> simp [Typed.initStep, Typed.atomView, hp', C.subobject, hs, hsV, hf, hvm, hab] at hg
  · rfl

theorem localVar_mem {a : Act} {x : String} {lv : LocalVar} (h : a.localVar x = some lv) :
    lv ∈ a.body.params.toList.map (·.var) ++ a.body.locals.toList :=
  List.mem_of_find?_eq_some h

end VerifiedCC.Proof.Progress
