/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsLower
import VerifiedCC.Proof.Lower.Syms

/-!
# The commons' rewrite keeps the intake (A2)

docs/design/COMMONS.md, section 3: the refinement statements read the
linked source `srcAt`, whose units are the units as elaborated with some
common definitions made retained declarations (`C.rewriteCommon`,
`rewriteProg`). The lowering's correctness (`Lower.correct`) is stated of
units that pass the intake (`LowersAt`, through `sourceCheckAt`) and are
`Typed` and `Scoped`. This file proves that the rewritten units do,
whenever the units as elaborated do (`sourceCheckAt_rewriteProg`), for
any names: the argument does not use that the intake refuses commons.

The rewrite changes each entry `g` of a unit's globals that is a common
definition (`GlobalVar.isCommonDef`: external, tentative, `common`, no
initialiser) of one of the names into
`{ g with status := .declaration, common := false }`, and keeps every
other field, every other entry and the rest of the unit.
Each check of the intake is monotone under it:

* the checks over the kept globals (defined, or declared and used:
  `Slice.checkAt`'s `defs` and `decls`, `checkComps`, `checkD72`,
  `checkLinkReach`, `Bounds.checkGlobal`, `Names.keptGlobals`,
  `Typed.checkAt`'s sizes) see the rewritten entry only when the unit
  uses it, and then check it as a declaration with the same type,
  alignment, attributes and (absent) initialiser, which
  `Slice.checkGlobal` checks as it checks the definition, with one
  refusal fewer (`common`);
* the references the slice records (`Result.refs`, its `used`) come from
  the checked definitions, the function bodies and the kept globals'
  initialisers, so a rewritten entry, which has no initialiser, adds
  none: each reference of the rewritten unit is one of the unit's, and the
  checks that read them (`checkStaticDecl`'s undefined internal
  functions, the used declarations, the twins, `checkLinkReach`'s roots)
  refuse no more;
* the checks over every global (`Bounds.checkAlign`, `alignPow2`,
  `checkMayAlias`, `Names.allSyms`) read only fields the rewrite keeps;
* the rest of the unit (its functions, composites, strings, pragmas) is
  unchanged, and the functions' typing facts (`Typed.func`) read the
  globals only through `C.declLinkage`, which the rewrite keeps
  (`declLinkage_rewriteProg`), and a lifted block-scope static's entry
  (`.vmStatic`), of no linkage, which the rewrite does not change.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile

variable {bf : Bool}

/-! ### The functions' typing facts -/

section Typed
open VerifiedCC.Frontend.Typed

/-- The context of a function body, of the rewritten unit. -/
abbrev ctxRw (N : List String) (X : Ctx) : Ctx := { X with P := rewriteProg N X.P }

theorem calleeCompat_ctxRw (N : List String) (X : Ctx) : calleeCompat (ctxRw N X) = calleeCompat X := rfl
theorem memberOk_ctxRw (N : List String) (X : Ctx) : memberOk (ctxRw N X) = memberOk X := rfl
theorem fits_ctxRw (N : List String) (X : Ctx) : fits (ctxRw N X) = fits X := rfl
theorem isVlaObj_ctxRw (N : List String) (X : Ctx) : isVlaObj (ctxRw N X) = isVlaObj X := rfl
theorem varTy_ctxRw (N : List String) (X : Ctx) : (ctxRw N X).varTy = X.varTy := rfl
theorem boundObjOk_ctxRw (N : List String) (X : Ctx) : boundObjOk (ctxRw N X) = boundObjOk X := rfl
theorem boundObjOk_rewriteProg (N : List String) (X : Ctx) :
    boundObjOk { X with P := rewriteProg N X.P } = boundObjOk X := rfl
theorem vars_ctxRw (N : List String) (X : Ctx) : (ctxRw N X).vars = X.vars := rfl
theorem T_ctxRw (N : List String) (X : Ctx) : (ctxRw N X).T = X.T := rfl
theorem enums_ctxRw (N : List String) (X : Ctx) : (ctxRw N X).P.enums = X.P.enums := rfl
theorem P_ctxRw (N : List String) (X : Ctx) : (ctxRw N X).P = rewriteProg N X.P := rfl
theorem retMem_ctxRw (N : List String) (X : Ctx) (ret : QualType) (e : Expr) :
    retMem (ctxRw N X) ret e = retMem X ret e := rfl

/-- The typing facts of an expression read the unit's globals only
through `C.declLinkage`, which the rewrite keeps. -/
theorem expr_ctxRw (N : List String) (X : Ctx) (e : Expr) (fl vl vo ao : Bool) (bf : Bool := false) :
    expr (ctxRw N X) e fl vl vo ao bf = expr X e fl vl vo ao bf := by
  have hd := declLinkage_rewriteProg N X.P
  induction e, fl, vl, vo, ao, bf using expr.induct
    (motive_2 := fun ty n vl vo ao bf => nodeF (ctxRw N X) ty n vl vo ao bf = nodeF X ty n vl vo ao bf)
    (motive_3 := fun e fl vl vo ao bf => lvalue (ctxRw N X) e fl vl vo ao bf = lvalue X e fl vl vo ao bf)
    (motive_4 := fun ty n fl vl vo ao bf => node' (ctxRw N X) ty n fl vl vo ao bf = node' X ty n fl vl vo ao bf)
    (motive_5 := fun es qs fl vl vo ao bf => argList (ctxRw N X) es qs fl vl vo ao bf = argList X es qs fl vl vo ao bf)
    (motive_6 := fun l r ty fl vl vo ao bf => aggAssignOk (ctxRw N X) l r ty fl vl vo ao bf = aggAssignOk X l r ty fl vl vo ao bf)
    (motive_7 := fun e fl vl vo ao => bfLvalue (ctxRw N X) e fl vl vo ao = bfLvalue X e fl vl vo ao)
  all_goals (intros; simp only [expr, nodeF, node', lvalue, bfLvalue, bfMemberOk, argList, aggAssignOk, callee, Ctx.varTy, memberOk,
    calleeCompat_ctxRw, enums_ctxRw, boundObjOk_ctxRw, boundObjOk_rewriteProg, atomTyOf, Bool.false_eq_true, ↓reduceIte, ctxRw,
    rewriteProg_composites, rewriteProg_enums, rewriteProg_strings, rewriteProg_functions, *]; try rfl)
  next =>
    rename_i _ b _ _ _ _ _ _ _ _ h1 h2 ih
    cases b <;> first | exact absurd rfl h1 | exact absurd rfl h2 | simp only [node', ih, rewriteProg_enums]

theorem lvalue_ctxRw (N : List String) (X : Ctx) (e : Expr) (fl vl vo ao : Bool) (bf : Bool := false) :
    lvalue (ctxRw N X) e fl vl vo ao bf = lvalue X e fl vl vo ao bf := by
  have hd := declLinkage_rewriteProg N X.P
  induction e, fl, vl, vo, ao, bf using lvalue.induct
    (motive_1 := fun e fl vl vo ao bf => expr (ctxRw N X) e fl vl vo ao bf = expr X e fl vl vo ao bf)
    (motive_2 := fun ty n vl vo ao bf => nodeF (ctxRw N X) ty n vl vo ao bf = nodeF X ty n vl vo ao bf)
    (motive_4 := fun ty n fl vl vo ao bf => node' (ctxRw N X) ty n fl vl vo ao bf = node' X ty n fl vl vo ao bf)
    (motive_5 := fun es qs fl vl vo ao bf => argList (ctxRw N X) es qs fl vl vo ao bf = argList X es qs fl vl vo ao bf)
    (motive_6 := fun l r ty fl vl vo ao bf => aggAssignOk (ctxRw N X) l r ty fl vl vo ao bf = aggAssignOk X l r ty fl vl vo ao bf)
    (motive_7 := fun e fl vl vo ao => bfLvalue (ctxRw N X) e fl vl vo ao = bfLvalue X e fl vl vo ao)
  all_goals (intros; simp only [expr, nodeF, node', lvalue, bfLvalue, bfMemberOk, argList, aggAssignOk, callee, Ctx.varTy, memberOk,
    calleeCompat_ctxRw, enums_ctxRw, boundObjOk_ctxRw, boundObjOk_rewriteProg, atomTyOf, Bool.false_eq_true, ↓reduceIte, ctxRw,
    rewriteProg_composites, rewriteProg_enums, rewriteProg_strings, rewriteProg_functions, *]; try rfl)
  next =>
    rename_i _ b _ _ _ _ _ _ _ _ h1 h2 ih
    cases b <;> first | exact absurd rfl h1 | exact absurd rfl h2 | simp only [node', ih, rewriteProg_enums]

theorem argList_ctxRw (N : List String) (X : Ctx) (es : List Expr) (qs : List QualType) (fl vl vo ao : Bool) (bf : Bool := false) :
    argList (ctxRw N X) es qs fl vl vo ao bf = argList X es qs fl vl vo ao bf := by
  have hd := declLinkage_rewriteProg N X.P
  induction es, qs, fl, vl, vo, ao, bf using argList.induct
    (motive_1 := fun e fl vl vo ao bf => expr (ctxRw N X) e fl vl vo ao bf = expr X e fl vl vo ao bf)
    (motive_2 := fun ty n vl vo ao bf => nodeF (ctxRw N X) ty n vl vo ao bf = nodeF X ty n vl vo ao bf)
    (motive_3 := fun e fl vl vo ao bf => lvalue (ctxRw N X) e fl vl vo ao bf = lvalue X e fl vl vo ao bf)
    (motive_4 := fun ty n fl vl vo ao bf => node' (ctxRw N X) ty n fl vl vo ao bf = node' X ty n fl vl vo ao bf)
    (motive_6 := fun l r ty fl vl vo ao bf => aggAssignOk (ctxRw N X) l r ty fl vl vo ao bf = aggAssignOk X l r ty fl vl vo ao bf)
    (motive_7 := fun e fl vl vo ao => bfLvalue (ctxRw N X) e fl vl vo ao = bfLvalue X e fl vl vo ao)
  all_goals (intros; simp only [expr, nodeF, node', lvalue, bfLvalue, bfMemberOk, argList, aggAssignOk, callee, Ctx.varTy, memberOk,
    calleeCompat_ctxRw, enums_ctxRw, boundObjOk_ctxRw, boundObjOk_rewriteProg, atomTyOf, Bool.false_eq_true, ↓reduceIte, ctxRw,
    rewriteProg_composites, rewriteProg_enums, rewriteProg_strings, rewriteProg_functions, *]; try rfl)
  next =>
    rename_i _ b _ _ _ _ _ _ _ _ h1 h2 ih
    cases b <;> first | exact absurd rfl h1 | exact absurd rfl h2 | simp only [node', ih, rewriteProg_enums]

theorem memStmt_ctxRw (N : List String) (X : Ctx) (e : Expr) (fl vo ao bf : Bool) :
    memStmt (ctxRw N X) e fl vo ao bf = memStmt X e fl vo ao bf := by
  have hd := declLinkage_rewriteProg N X.P
  unfold memStmt memCallOk
  split
  · simp only [expr_ctxRw, argList_ctxRw, callee, calleeCompat_ctxRw, enums_ctxRw, T_ctxRw, ctxRw, rewriteProg_composites,
      rewriteProg_enums, rewriteProg_functions, *]
  · split <;> simp only [expr_ctxRw, lvalue_ctxRw, argList_ctxRw, callee, calleeCompat_ctxRw, enums_ctxRw, T_ctxRw, ctxRw,
      rewriteProg_composites, rewriteProg_enums, rewriteProg_functions, *]
  · rfl

theorem initStep_ctxRw (N : List String) (X : Ctx) (ty : QualType) (st : InitStep) (fl vl vo ao : Bool) (bf : Bool := false) :
    initStep (ctxRw N X) ty st fl vl vo ao bf = initStep X ty st fl vl vo ao bf := by
  cases st <;> cases fl <;> cases vl <;>
    simp only [initStep, atomVolInit, expr_ctxRw, fits_ctxRw, ctxRw, rewriteProg_composites, rewriteProg_enums]

/-- A lifted block-scope static's entry (`.vmStatic`) is of no linkage,
which no rewritten entry is. -/
theorem find_rewriteProg (N : List String) (P : Program) (s : String) :
    (rewriteProg N P).globals.toList.find? (·.symbol == s) =
      (P.globals.toList.find? (·.symbol == s)).map (C.rewriteCommon N) := by
  simp only [rewriteProg, Array.toList_map, List.find?_map]
  rw [show ((fun x : GlobalVar => x.symbol == s) ∘ C.rewriteCommon N) = (fun x => x.symbol == s) from
    funext fun g => by simp]

theorem vmStatic_rewriteCommon (N : List String) (ty : QualType) (v : GlobalVar) :
    ((C.rewriteCommon N v).linkage == .none && (C.rewriteCommon N v).status != .declaration &&
        vmBacks ty (C.rewriteCommon N v).type) =
      (v.linkage == .none && v.status != .declaration && vmBacks ty v.type) := by
  cases hr : Rewritten N v
  · rw [rewriteCommon_of_not hr]
  · rw [rewriteCommon_of hr, isCommonDef_linkage (Bool.and_eq_true_iff.mp hr).1]; rfl

theorem stmt_ctxRw (N : List String) (X : Ctx) (ret : QualType) (s : Stmt) (fl vl vo ao bf mo : Bool) :
    stmt (ctxRw N X) ret s fl vl vo ao bf mo = stmt X ret s fl vl vo ao bf mo := by
  induction s, fl, vl, vo, ao, bf, mo using stmt.induct (X := X)
    (motive2 := fun ss fl vl vo ao bf mo => stmts (ctxRw N X) ret ss fl vl vo ao bf mo = stmts X ret ss fl vl vo ao bf mo)
    (motive3 := fun ss fl vl vo ao bf mo => stmtList (ctxRw N X) ret ss fl vl vo ao bf mo = stmtList X ret ss fl vl vo ao bf mo)
  case case1 _ _ _ _ _ _ h ih =>
    rw [stmt.eq_1, stmt.eq_1]; split <;> simp_all
  case case2 _ _ _ _ _ h =>
    rw [stmt.eq_1, stmt.eq_1]; split <;> simp_all [expr_ctxRw, memStmt_ctxRw]
  all_goals (intros; first
    | (simp only [stmt, stmts, stmtList, expr_ctxRw, initStep_ctxRw, enums_ctxRw, isVlaObj_ctxRw, varTy_ctxRw, retMem_ctxRw,
        boundObjOk_ctxRw, vars_ctxRw,
        find_rewriteProg, Option.any_map, vmStatic_rewriteCommon, *]; done)
    | (rw [stmt.eq_def, stmt.eq_def]; simp only [expr_ctxRw, retMem_ctxRw, enums_ctxRw, rewriteProg_enums, varTy_ctxRw, find_rewriteProg,
        boundObjOk_ctxRw, vars_ctxRw,
        Option.any_map, vmStatic_rewriteCommon, *]))

end Typed

/-! ### The rewritten entries -/

/-- The rewrite changes an entry only into a declaration of it: a
rewritten entry was a common definition (tentative, external, no
initialiser), and keeps every field but its status and `common`. -/
theorem rewriteCommon_cases (N : List String) (g : GlobalVar) :
    C.rewriteCommon N g = g ∨
      (g.isCommonDef = true ∧ C.rewriteCommon N g = { g with status := .declaration, common := false }) := by
  cases hr : Rewritten N g
  · exact .inl (rewriteCommon_of_not hr)
  · exact .inr ⟨(Bool.and_eq_true_iff.mp hr).1, rewriteCommon_of hr⟩

/-- **A kept entry of the rewritten unit is the rewrite of a kept entry
of the unit**, for any test of use `U'` that implies the unit's `U`: an
unchanged entry is kept as before, and a rewritten one was a tentative
definition, kept whether used or not. -/
theorem kept_rewrite {N : List String} {P : Program} {U U' : String → Bool} (hU : ∀ s, U' s = true → U s = true)
    {g' : GlobalVar} (hg : g' ∈ (rewriteProg N P).globals.toList)
    (hk : (g'.status != .declaration || U' g'.symbol) = true) :
    ∃ g ∈ P.globals.toList, (g.status != .declaration || U g.symbol) = true ∧ g' = C.rewriteCommon N g := by
  simp only [rewriteProg, Array.toList_map, List.mem_map] at hg
  obtain ⟨g, hg, rfl⟩ := hg
  refine ⟨g, hg, ?_, rfl⟩
  rcases rewriteCommon_cases N g with h | ⟨hc, -⟩
  · rw [h] at hk
    simp only [Bool.or_eq_true] at hk ⊢
    exact hk.imp id (hU _)
  · rw [isCommonDef_status hc]; rfl

/-! ### The slice's results -/

section Res
open VerifiedCC.Frontend.Slice

theorem rej_app (a b : Result) : (a ++ b).rejections = a.rejections ++ b.rejections := rfl
theorem refs_app (a b : Result) : (a ++ b).refs = a.refs ++ b.refs := rfl
theorem rej_ok : (ok : Result).rejections = #[] := rfl
theorem refs_ok : (ok : Result).refs = #[] := rfl

/-- A fold step that appends `G x` to the accumulator, up to its
rejections and references. -/
def AppStep {α : Type} (S : Result → α → Result) (G : α → Result) : Prop :=
  ∀ acc x, (S acc x).rejections = acc.rejections ++ (G x).rejections ∧ (S acc x).refs = acc.refs ++ (G x).refs

theorem appStep_app {α : Type} (G : α → Result) : AppStep (fun acc x => acc ++ G x) G :=
  fun _ _ => ⟨rfl, rfl⟩

theorem appStep_ite {α : Type} (c : α → Bool) (F : α → Result) :
    AppStep (fun acc x => if c x then acc ++ F x else acc) (fun x => if c x then F x else ok) := by
  intro acc x
  by_cases h : c x = true
  · simp only [h, ↓reduceIte]; exact ⟨rfl, rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, rej_ok, refs_ok, Array.append_empty, and_self]

theorem foldl_rej_eq {α : Type} {S : Result → α → Result} {G : α → Result} (h : AppStep S G) :
    ∀ (l : List α) (r : Result), (l.foldl S r).rejections = r.rejections ++ (l.foldl S ok).rejections ∧
      (l.foldl S r).refs = r.refs ++ (l.foldl S ok).refs
  | [], r => by simp [rej_ok, refs_ok]
  | x :: l, r => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_rej_eq h l (S r x)
    obtain ⟨h3, h4⟩ := foldl_rej_eq h l (S ok x)
    rw [h1, h2, h3, h4, (h r x).1, (h r x).2, (h ok x).1, (h ok x).2]
    simp [rej_ok, refs_ok, Array.append_assoc]

theorem foldl_rej {α : Type} {S : Result → α → Result} {G : α → Result} (h : AppStep S G) :
    ∀ (l : List α) (r : Result), (l.foldl S r).rejections = #[] ↔
      r.rejections = #[] ∧ ∀ x ∈ l, (G x).rejections = #[]
  | [], r => by simp
  | x :: l, r => by
    simp only [List.foldl_cons, foldl_rej h l (S r x), (h r x).1, Array.append_eq_empty_iff, List.mem_cons,
      forall_eq_or_imp, and_assoc]

theorem foldl_refs {α : Type} {S : Result → α → Result} {G : α → Result} (h : AppStep S G) :
    ∀ (l : List α) (r : Result) (s : String), s ∈ (l.foldl S r).refs ↔
      s ∈ r.refs ∨ ∃ x ∈ l, s ∈ (G x).refs
  | [], r, s => by simp
  | x :: l, r, s => by
    simp only [List.foldl_cons, foldl_refs h l (S r x), (h r x).2, Array.mem_append, List.mem_cons,
      exists_eq_or_imp, or_assoc]

/-- A clean fold over the rewritten list, from a clean fold over the
list, entry by entry. -/
theorem foldl_rej_of {α : Type} {S S' : Result → α → Result} {G G' : α → Result} (h : AppStep S G)
    (h' : AppStep S' G') {l l' : List α} {r r' : Result} (hr : r'.rejections = #[])
    (hx : ∀ x' ∈ l', (G' x').rejections = #[] ∨ ∃ x ∈ l, ((G x).rejections = #[] → (G' x').rejections = #[]))
    (hc : (l.foldl S r).rejections = #[]) : (l'.foldl S' r').rejections = #[] := by
  rw [foldl_rej h] at hc
  rw [foldl_rej h']
  refine ⟨hr, fun x' hx' => ?_⟩
  rcases hx x' hx' with h1 | ⟨x, hxl, h2⟩
  · exact h1
  · exact h2 (hc.2 x hxl)

end Res

/-! ### `reachAll` is monotone in its roots

`Slice.checkLinkReach` walks the structures and unions reachable from
the types of the kept globals and functions (`reachAll`); the rewritten
unit's roots are among the unit's, so its walk succeeds when the unit's
does. `SliceWalk` reads the walk as a property of the entries
reachable from the roots: the walk expands each entry at most once, and
its fuel covers every occurrence it pops (each root and each successor
of an expanded entry) and the final check of the empty worklist. -/

namespace SliceWalk
open VerifiedCC.Frontend.Slice

/-- The entries a member of `d` names (the walk's successors). -/
def kids (d : Composite) : List Nat := d.members.toList.flatMap fun m => QualType.comps m.type

/-- The entries reachable from those `R` holds of, through `kids`. -/
inductive Reach (cs : Array Composite) (R : Nat → Prop) : Nat → Prop
  | root {c : Nat} : R c → Reach cs R c
  | step {c c' : Nat} {d : Composite} : Reach cs R c → cs[c]? = some d → c' ∈ kids d → Reach cs R c'

theorem Reach.mono {cs : Array Composite} {R R' : Nat → Prop} (h : ∀ c, R c → R' c) {c : Nat}
    (hr : Reach cs R c) : Reach cs R' c := by
  induction hr with
  | root h1 => exact .root (h _ h1)
  | step _ h2 h3 ih => exact .step ih h2 h3

/-- The entry exists and has the property. -/
def GoodAt (cs : Array Composite) (p : Composite → Bool) (c : Nat) : Prop := ∃ d, cs[c]? = some d ∧ p d = true

/-- The seen entries of the walk. -/
abbrev Seen (seen : Array Bool) (c : Nat) : Prop := seen[c]?.getD false = true

theorem seen_set {seen : Array Bool} {c s : Nat} (hc : c < seen.size) :
    Seen (seen.set! c true) s ↔ Seen seen s ∨ s = c := by
  unfold Seen
  show ((seen.setIfInBounds c true)[s]?.getD false = true) ↔ _
  rw [Array.getElem?_setIfInBounds]
  by_cases h : c = s
  · subst h; simp [hc]
  · simp only [h, ↓reduceIte]
    exact ⟨Or.inl, fun h' => h'.elim id (fun e => absurd e.symm h)⟩

/-- The walk's invariant: each seen entry is good, and each entry a seen
entry names is seen or still to visit. -/
def WalkInv (cs : Array Composite) (p : Composite → Bool) (seen : Array Bool) (todo : List Nat) : Prop :=
  ∀ s, Seen seen s → GoodAt cs p s ∧ ∀ d, cs[s]? = some d → ∀ c' ∈ kids d, Seen seen c' ∨ c' ∈ todo

theorem go_sound (cs : Array Composite) (p : Composite → Bool) :
    ∀ (fuel : Nat) (todo : List Nat) (seen : Array Bool), seen.size = cs.size →
      reachAllGo cs p fuel todo seen = true → WalkInv cs p seen todo →
      ∀ c, Reach cs (fun x => x ∈ todo ∨ Seen seen x) c → GoodAt cs p c
  | 0, _, _, _, h, _, _, _ => by simp [reachAllGo] at h
  | _ + 1, [], seen, _, _, hI, c, hr => by
    have : Seen seen c := by
      induction hr with
      | root h1 => simpa using h1
      | step _ h2 h3 ih => exact ((hI _ ih).2 _ h2 _ h3).resolve_right (by simp)
    exact (hI c this).1
  | fuel + 1, c :: todo, seen, hsz, h, hI, x, hr => by
    simp only [reachAllGo] at h
    cases hd : cs[c]? with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      by_cases hs : seen[c]?.getD false = true
      · simp only [hs, ↓reduceIte] at h
        refine go_sound cs p fuel todo seen hsz h (fun s h1 => ⟨(hI s h1).1, fun d' h2 c' h3 => ?_⟩) x
          (hr.mono fun y hy => ?_)
        · rcases (hI s h1).2 d' h2 c' h3 with h4 | h4
          · exact .inl h4
          · rcases List.mem_cons.1 h4 with rfl | h5
            · exact .inl hs
            · exact .inr h5
        · rcases hy with hy | hy
          · rcases List.mem_cons.1 hy with rfl | h5
            · exact .inr hs
            · exact .inl h5
          · exact .inr hy
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hc : c < seen.size := by
          rw [hsz]; exact (Array.getElem?_eq_some_iff.1 hd).1
        have hgood : GoodAt cs p c := ⟨d, hd, h.1⟩
        have hsz' : (seen.set! c true).size = cs.size := by
          show (seen.setIfInBounds c true).size = _; rw [Array.size_setIfInBounds, hsz]
        have hI' : WalkInv cs p (seen.set! c true) (kids d ++ todo) := by
          intro s h1
          rcases (seen_set hc).1 h1 with h1 | rfl
          · refine ⟨(hI s h1).1, fun d' h2 c' h3 => ?_⟩
            rcases (hI s h1).2 d' h2 c' h3 with h4 | h4
            · exact .inl ((seen_set hc).2 (.inl h4))
            · rcases List.mem_cons.1 h4 with rfl | h5
              · exact .inl ((seen_set hc).2 (.inr rfl))
              · exact .inr (List.mem_append_right _ h5)
          · refine ⟨hgood, fun d' h2 c' h3 => .inr ?_⟩
            rw [hd] at h2; cases h2
            exact List.mem_append_left _ h3
        have hall := go_sound cs p fuel (kids d ++ todo) (seen.set! c true) hsz' h.2 hI'
        -- Each entry reachable from the old roots is `c` or reachable
        -- from the new ones.
        have key : ∀ y, Reach cs (fun x => x ∈ c :: todo ∨ Seen seen x) y →
            y = c ∨ Reach cs (fun x => x ∈ kids d ++ todo ∨ Seen (seen.set! c true) x) y := by
          intro y hy
          induction hy with
          | root h1 =>
            rcases h1 with h1 | h1
            · rcases List.mem_cons.1 h1 with rfl | h5
              · exact .inl rfl
              · exact .inr (.root (.inl (List.mem_append_right _ h5)))
            · exact .inr (.root (.inr ((seen_set hc).2 (.inl h1))))
          | step _ h2 h3 ih =>
            rcases ih with rfl | ih
            · rw [hd] at h2; cases h2
              exact .inr (.root (.inl (List.mem_append_left _ h3)))
            · exact .inr (.step ih h2 h3)
        rcases key x hr with rfl | h'
        · exact hgood
        · exact hall x h'

/-- The successors of entry `i`, counted. -/
def kidsAt (cs : Array Composite) (i : Nat) : Nat :=
  match cs[i]? with
  | some d => (kids d).length
  | none => 0

/-- The successors of the entries not yet seen, counted: what the walk
may still push. -/
def unseenKids (cs : Array Composite) (seen : Array Bool) : Nat :=
  ((List.range cs.size).map fun i => if seen[i]?.getD false then 0 else kidsAt cs i).sum

theorem sum_range_update {c : Nat} {f g : Nat → Nat} (hfg : ∀ i, i ≠ c → f i = g i) :
    ∀ n, c < n → ((List.range n).map f).sum + g c = ((List.range n).map g).sum + f c
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hc : c < n
    · have := sum_range_update hfg n hc
      rw [hfg n (Nat.ne_of_gt hc)]
      omega
    · have hcn : c = n := by omega
      subst hcn
      have : (List.range c).map f = (List.range c).map g :=
        List.map_congr_left fun i hi => hfg i (Nat.ne_of_lt (List.mem_range.1 hi))
      rw [this]; omega

theorem unseenKids_set {cs : Array Composite} {seen : Array Bool} {c : Nat} (hsz : seen.size = cs.size)
    (hc : c < cs.size) (hs : ¬ Seen seen c) :
    unseenKids cs (seen.set! c true) + kidsAt cs c = unseenKids cs seen := by
  unfold unseenKids
  have hc' : c < seen.size := hsz ▸ hc
  have := sum_range_update (c := c) (f := fun i => if (seen.set! c true)[i]?.getD false then 0 else kidsAt cs i)
    (g := fun i => if seen[i]?.getD false then 0 else kidsAt cs i) (fun i hi => by
      have e : ((seen.set! c true)[i]?.getD false = true) ↔ (seen[i]?.getD false = true) := by
        rw [show ((seen.set! c true)[i]?.getD false = true) = Seen (seen.set! c true) i from rfl, seen_set hc']
        exact ⟨fun h => h.resolve_right hi, Or.inl⟩
      by_cases h : seen[i]?.getD false = true
      · simp only [h, e.2 h, ↓reduceIte]
      · have h' : ¬ ((seen.set! c true)[i]?.getD false = true) := fun h' => h (e.1 h')
        simp only [Bool.not_eq_true] at h h'
        simp only [h, h', Bool.false_eq_true, ↓reduceIte]) cs.size hc
  have h1 : ((seen.set! c true)[c]?.getD false) = true := (seen_set hc').2 (.inr rfl)
  have h2 : (seen[c]?.getD false) = false := by simpa using hs
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at this
  omega

theorem go_complete (cs : Array Composite) (p : Composite → Bool) :
    ∀ (fuel : Nat) (todo : List Nat) (seen : Array Bool), seen.size = cs.size →
      (∀ c, Reach cs (· ∈ todo) c → GoodAt cs p c) → todo.length + unseenKids cs seen < fuel →
      reachAllGo cs p fuel todo seen = true
  | 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _, _ => by simp [reachAllGo]
  | fuel + 1, c :: todo, seen, hsz, hg, hf => by
    obtain ⟨d, hd, hp⟩ := hg c (.root (List.mem_cons_self ..))
    simp only [reachAllGo, hd]
    by_cases hs : seen[c]?.getD false = true
    · simp only [hs, ↓reduceIte]
      exact go_complete cs p fuel todo seen hsz
        (fun x hx => hg x (hx.mono fun y hy => List.mem_cons_of_mem _ hy)) (by simp at hf; omega)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, hp, Bool.true_and]
      have hc : c < cs.size := (Array.getElem?_eq_some_iff.1 hd).1
      have hsz' : (seen.set! c true).size = cs.size := by
        show (seen.setIfInBounds c true).size = _; rw [Array.size_setIfInBounds, hsz]
      have hk := unseenKids_set hsz hc hs
      have hka : kidsAt cs c = (kids d).length := by simp [kidsAt, hd]
      refine go_complete cs p fuel (kids d ++ todo) (seen.set! c true) hsz' (fun x hx => hg x ?_) ?_
      · refine hx.rec (motive := fun x _ => Reach cs (· ∈ c :: todo) x) (fun h1 => ?_) (fun _ h2 h3 ih => .step ih h2 h3)
        rcases List.mem_append.1 h1 with h1 | h1
        · exact .step (.root (List.mem_cons_self ..)) hd h1
        · exact .root (List.mem_cons_of_mem _ h1)
      · simp only [List.length_append, List.length_cons] at hf ⊢
        omega

theorem foldl_add_sum {α : Type} (w : α → Nat) : ∀ (l : List α) (n : Nat),
    l.foldl (fun k a => k + w a) n = n + (l.map w).sum
  | [], n => by simp
  | a :: l, n => by simp only [List.foldl_cons, foldl_add_sum w l, List.map_cons, List.sum_cons]; omega

theorem unseenKids_init (cs : Array Composite) :
    unseenKids cs (Array.replicate cs.size false) =
      cs.foldl (fun n d => n + d.members.foldl (fun k m => k + (QualType.comps m.type).length) 0) 0 := by
  rw [← Array.foldl_toList, foldl_add_sum, Nat.zero_add]
  unfold unseenKids
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, Array.getElem?_replicate, h1, ↓reduceIte, Option.getD_some,
    Bool.false_eq_true, kidsAt, Array.getElem?_eq_getElem h1, Array.getElem_toList]
  rw [← Array.foldl_toList, foldl_add_sum, Nat.zero_add, kids, List.length_flatMap]

/-- **The walk succeeds on fewer roots**: `reachAll` holds of every list
of roots among those of a list it holds of. -/
theorem reachAll_mono {cs : Array Composite} {p : Composite → Bool} {roots roots' : List Nat}
    (h : reachAll cs p roots = true) (hsub : ∀ c ∈ roots', c ∈ roots) : reachAll cs p roots' = true := by
  unfold reachAll at h ⊢
  have hsz : (Array.replicate cs.size false).size = cs.size := Array.size_replicate
  have hnone : ∀ s, ¬ Seen (Array.replicate cs.size false) s := by
    intro s hs
    simp only [Seen, Array.getElem?_replicate] at hs
    split at hs <;> simp at hs
  have hg := go_sound cs p _ roots _ hsz h (fun s hs => absurd hs (hnone s))
  refine go_complete cs p _ roots' _ hsz (fun c hc => hg c (hc.mono fun x hx => .inl (hsub x hx))) ?_
  rw [unseenKids_init]; omega

end SliceWalk

export SliceWalk (reachAll_mono)

/-! ### The slice (`Slice.checkAt`) -/

section Slice
open VerifiedCC.Frontend.Slice

theorem appStep_ite2 {α : Type} (c : α → Bool) (F G : α → Result) :
    AppStep (fun acc x => if c x then acc ++ F x ++ G x else acc) (fun x => if c x then F x ++ G x else ok) := by
  intro acc x
  by_cases h : c x = true
  · simp only [h, ↓reduceIte, rej_app, refs_app, Array.append_assoc, and_self]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, rej_ok, refs_ok, Array.append_empty, and_self]

theorem appStep_ite2' {α : Type} (c : α → Bool) (F G : α → Result) :
    AppStep (fun acc x => if c x then acc else acc ++ F x ++ G x) (fun x => if c x then ok else F x ++ G x) := by
  intro acc x
  by_cases h : c x = true
  · simp only [h, ↓reduceIte, rej_ok, refs_ok, Array.append_empty, and_self]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, rej_app, refs_app, Array.append_assoc, and_self]

theorem appStep_ite' {α : Type} (c : α → Bool) (F : α → Result) :
    AppStep (fun acc x => if c x then acc else acc ++ F x) (fun x => if c x then ok else F x) := by
  intro acc x
  by_cases h : c x = true
  · simp only [h, ↓reduceIte, rej_ok, refs_ok, Array.append_empty, and_self]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩

/-- A fold whose every entry contributes nothing or what it contributed
before refuses no more and refers to no more. -/
theorem foldl_sub {α : Type} {S S' : Result → α → Result} {G G' : α → Result} (h : AppStep S G)
    (h' : AppStep S' G') {l : List α} (hx : ∀ x ∈ l, G' x = ok ∨ G' x = G x) (r : Result) :
    ((l.foldl S r).rejections = #[] → (l.foldl S' r).rejections = #[]) ∧
      ∀ s ∈ (l.foldl S' r).refs, s ∈ (l.foldl S r).refs := by
  refine ⟨fun hc => foldl_rej_of h h' (l := l) (l' := l) ((foldl_rej h l r).1 hc).1 (fun x hx' => ?_) hc,
    fun s hs => ?_⟩
  · rcases hx x hx' with e | e
    · exact .inl (by rw [e]; rfl)
    · exact .inr ⟨x, hx', fun h2 => e ▸ h2⟩
  · rcases (foldl_refs h' l r s).1 hs with h1 | ⟨x, hxl, h2⟩
    · exact (foldl_refs h l r s).2 (.inl h1)
    · rcases hx x hxl with e | e
      · rw [e] at h2; simp [refs_ok] at h2
      · exact (foldl_refs h l r s).2 (.inr ⟨x, hxl, e ▸ h2⟩)

/-- **`checkGlobal` of a rewritten entry** refuses no more than of the
definition: the rewritten entry is a declaration with `common` cleared,
so no common definition (`GlobalVar.isCommonDef`), and the const-common
refusal (`slice.const-common`) passes it; the other checks do not read
the status or `common`. -/
theorem checkGlobal_rewriteCommon {es : Array EnumInfo} {N : List String} {g : GlobalVar} {fl : Bool}
    (h : (checkGlobal es g fl).rejections = #[]) : (checkGlobal es (C.rewriteCommon N g) fl).rejections = #[] := by
  rcases rewriteCommon_cases N g with e | ⟨-, e⟩
  · rw [e]; exact h
  · rw [e]
    simp only [checkGlobal, rej_app, Array.append_eq_empty_iff] at h ⊢
    simp only [and_assoc] at h ⊢
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
    simp [GlobalVar.isCommonDef, rej_ok]

theorem checkGlobalEnumStr_rewriteCommon (cs : Array Composite) (es : Array EnumInfo) (N : List String) (g : GlobalVar) :
    checkGlobalEnumStr cs es (C.rewriteCommon N g) = checkGlobalEnumStr cs es g := by
  rcases rewriteCommon_cases N g with e | ⟨-, e⟩ <;> rw [e]; rfl

theorem checkCovered_rewriteProg (N : List String) (P : Program) :
    checkCovered (rewriteProg N P) = checkCovered P := rfl

theorem retMemDefOk_rewriteProg (N : List String) (P : Program) :
    retMemDefOk (rewriteProg N P) = retMemDefOk P := rfl

theorem checkVaUses_rewriteProg (N : List String) (P : Program) :
    checkVaUses (rewriteProg N P) = checkVaUses P := rfl

/-- `checkStaticDecl` refuses no more at fewer used symbols, and refers
to none. -/
theorem checkStaticDecl_mono {u u' : List String} (hu : ∀ s ∈ u', s ∈ u) {f : FunctionDecl}
    (h : (checkStaticDecl u f).rejections = #[]) : (checkStaticDecl u' f).rejections = #[] := by
  unfold checkStaticDecl at h ⊢
  by_cases hc : (f.linkage != .external && f.body.isNone && u'.contains f.symbol) = true
  · have hc' : (f.linkage != .external && f.body.isNone && u.contains f.symbol) = true := by
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc ⊢
      exact ⟨hc.1, hu _ hc.2⟩
    simp only [hc', ↓reduceIte] at h; cases h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

theorem checkStaticDecl_refs (u : List String) (f : FunctionDecl) : (checkStaticDecl u f).refs = #[] := by
  unfold checkStaticDecl; split <;> rfl

theorem staticDecls_refs (u : List String) (l : List FunctionDecl) :
    (l.foldl (fun acc f => acc ++ checkStaticDecl u f) ok).refs = #[] := by
  apply Array.eq_empty_iff_forall_not_mem.mpr
  intro s hs
  rcases (foldl_refs (appStep_app (checkStaticDecl u)) l ok s).1 hs with h | ⟨f, -, h⟩
  · simp [refs_ok] at h
  · rw [checkStaticDecl_refs] at h; simp at h

/-- The definitions' checks (`defsCheck`) of the rewritten unit: a
rewritten entry is a declaration, which they skip. -/
theorem defsCheck_rewriteProg (N : List String) (fl : Bool) (P : Program)
    (h : (defsCheck fl P).rejections = #[]) :
    (defsCheck fl (rewriteProg N P)).rejections = #[] ∧
      ∀ s ∈ (defsCheck fl (rewriteProg N P)).refs, s ∈ (defsCheck fl P).refs := by
  have hstep := appStep_ite2' (fun g : GlobalVar => g.status == .declaration) (fun g => checkGlobal P.enums g fl)
    (fun g => checkGlobalEnumStr P.composites P.enums g)
  have hstep' := appStep_ite2' (fun g : GlobalVar => (C.rewriteCommon N g).status == .declaration)
    (fun g => checkGlobal P.enums (C.rewriteCommon N g) fl) (fun g => checkGlobalEnumStr P.composites P.enums (C.rewriteCommon N g))
  have hx : ∀ g ∈ P.globals.toList,
      (if (C.rewriteCommon N g).status == .declaration then ok else (checkGlobal P.enums (C.rewriteCommon N g) fl ++ checkGlobalEnumStr P.composites P.enums (C.rewriteCommon N g))) = ok ∨
      (if (C.rewriteCommon N g).status == .declaration then ok else (checkGlobal P.enums (C.rewriteCommon N g) fl ++ checkGlobalEnumStr P.composites P.enums (C.rewriteCommon N g))) =
        (if g.status == .declaration then ok else (checkGlobal P.enums g fl ++ checkGlobalEnumStr P.composites P.enums g)) := by
    intro g _
    rcases rewriteCommon_cases N g with e | ⟨-, e⟩
    · rw [e]; exact .inr rfl
    · rw [e]; exact .inl rfl
  obtain ⟨hA1, hA2⟩ := foldl_sub hstep hstep' hx ok
  have hg : (rewriteProg N P).globals.toList.foldl
      (fun acc g => if g.status == .declaration then acc else acc ++ checkGlobal P.enums g fl ++ checkGlobalEnumStr P.composites P.enums g) ok =
      P.globals.toList.foldl (fun acc g => if (C.rewriteCommon N g).status == .declaration then acc
        else acc ++ checkGlobal P.enums (C.rewriteCommon N g) fl ++ checkGlobalEnumStr P.composites P.enums (C.rewriteCommon N g)) ok := by
    simp only [rewriteProg, Array.toList_map, List.foldl_map]
  unfold defsCheck at h ⊢
  simp only [rewriteProg_functions, rewriteProg_enums, rewriteProg_composites, checkCovered_rewriteProg, checkVaUses_rewriteProg,
    retMemDefOk_rewriteProg, usedSyms_rewriteProg] at h ⊢
  rw [hg]
  generalize P.globals.toList.foldl (fun acc g => if (C.rewriteCommon N g).status == .declaration then acc
    else acc ++ checkGlobal P.enums (C.rewriteCommon N g) fl ++ checkGlobalEnumStr P.composites P.enums (C.rewriteCommon N g)) ok = A' at hA1 hA2 ⊢
  generalize P.globals.toList.foldl (fun acc g => if g.status == .declaration then acc
    else acc ++ checkGlobal P.enums g fl ++ checkGlobalEnumStr P.composites P.enums g) ok = A at hA1 hA2 h ⊢
  generalize P.functions.toList.foldl (fun acc f => if (f.body.isSome || f.definition != .none) = true then
    acc ++ checkFunction P.enums f fl (retMemDefOk P f) ++ checkCovered P f ++ checkVaUses P f else acc) ok = B at h ⊢
  have hsd := appStep_app (checkStaticDecl (C.usedSyms P ++ (A ++ B).refs.toList))
  have hsd' := appStep_app (checkStaticDecl (C.usedSyms P ++ (A' ++ B).refs.toList))
  have hu : ∀ s ∈ C.usedSyms P ++ (A' ++ B).refs.toList, s ∈ C.usedSyms P ++ (A ++ B).refs.toList := by
    intro s hs
    simp only [List.mem_append, refs_app, Array.toList_append, Array.mem_toList_iff] at hs ⊢
    rcases hs with hs | hs | hs
    · exact .inl hs
    · exact .inr (.inl (hA2 s hs))
    · exact .inr (.inr hs)
  simp only [rej_app, Array.append_eq_empty_iff] at h
  refine ⟨?_, fun s hs => ?_⟩
  · simp only [rej_app, Array.append_eq_empty_iff]
    refine ⟨⟨hA1 h.1.1, h.1.2⟩, ?_⟩
    refine foldl_rej_of hsd hsd' rfl (fun f hf => .inr ⟨f, hf, checkStaticDecl_mono hu⟩) h.2
  · simp only [refs_app, Array.mem_append] at hs ⊢
    rcases hs with (hs | hs) | hs
    · exact .inl (.inl (hA2 s hs))
    · exact .inl (.inr hs)
    · rw [staticDecls_refs] at hs; simp at hs

/-- The kept test (`status != .declaration || U symbol`). -/
abbrev KeptAt (U : String → Bool) (g : GlobalVar) : Bool := g.status != .declaration || U g.symbol

/-- **A fold over the kept globals** of the rewritten unit, for a check
`F` that reads none of the fields the rewrite changes, refuses no more
and refers to no more, at any test of use that implies the unit's. -/
theorem keptFold_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) {F : GlobalVar → Result}
    (hF : ∀ g ∈ P.globals.toList, F (C.rewriteCommon N g) = F g) (r : Result) :
    ((P.globals.toList.foldl (fun acc g => if KeptAt U g then acc ++ F g else acc) r).rejections = #[] →
      ((rewriteProg N P).globals.toList.foldl (fun acc g => if KeptAt U' g then acc ++ F g else acc) r).rejections =
        #[]) ∧
    ∀ s ∈ ((rewriteProg N P).globals.toList.foldl (fun acc g => if KeptAt U' g then acc ++ F g else acc) r).refs,
      s ∈ (P.globals.toList.foldl (fun acc g => if KeptAt U g then acc ++ F g else acc) r).refs := by
  simp only [rewriteProg, Array.toList_map, List.foldl_map]
  refine foldl_sub (appStep_ite (KeptAt U) F)
    (appStep_ite (fun g => KeptAt U' (C.rewriteCommon N g)) (fun g => F (C.rewriteCommon N g))) (fun g hg => ?_) r
  by_cases hk : KeptAt U' (C.rewriteCommon N g) = true
  · obtain ⟨g₀, -, hk₀, e⟩ := kept_rewrite (P := P) (N := N) hU
      (by simp only [rewriteProg, Array.toList_map]; exact List.mem_map_of_mem hg) hk
    have hk' : KeptAt U g = true := by
      rcases rewriteCommon_cases N g with e' | ⟨hc, -⟩
      · rw [e'] at hk; simp only [KeptAt, Bool.or_eq_true] at hk ⊢; exact hk.imp id (hU _)
      · simp only [KeptAt, isCommonDef_status hc]; rfl
    refine .inr ?_
    simp only [hk, hk', ↓reduceIte, hF g hg]
  · exact .inl (by simp only [hk, Bool.false_eq_true, ↓reduceIte])

/-- The rewrite keeps the fields `compGlobal` reads. -/
theorem compGlobal_rewriteCommon (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (N : List String) (g : GlobalVar) :
    compGlobal cs es fs (C.rewriteCommon N g) = compGlobal cs es fs g := by
  rcases rewriteCommon_cases N g with e | ⟨-, e⟩ <;> rw [e]; rfl

theorem globalRoots_rewriteCommon (N : List String) (g : GlobalVar) :
    globalRoots (C.rewriteCommon N g) = globalRoots g := by
  rcases rewriteCommon_cases N g with e | ⟨-, e⟩ <;> rw [e]; rfl

theorem reject_ne (id : String) (loc : SrcPos) (msg : String) : (reject id loc msg).rejections ≠ #[] := by
  simp [reject]

/-- `checkLinkReach` of the rewritten unit: its roots are among the
unit's (`reachAll_mono`). -/
theorem checkLinkReach_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) (h : (checkLinkReach P U).rejections = #[]) :
    checkLinkReach (rewriteProg N P) U' = ok := by
  unfold checkLinkReach at h ⊢
  have hr : reachAll P.composites (linkFree P.enums)
      ((P.globals.toList.filter fun g => g.status != .declaration || U g.symbol).flatMap globalRoots ++
        (P.functions.toList.filter fun f => f.body.isSome || f.definition != .none || U f.symbol).flatMap funRoots) =
      true := by
    apply Classical.byContradiction
    intro hn
    simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact reject_ne _ _ _ h
    · split at h
      · exact reject_ne _ _ _ h
      · exact reject_ne _ _ _ h
  have hr' : reachAll (rewriteProg N P).composites (linkFree (rewriteProg N P).enums)
      (((rewriteProg N P).globals.toList.filter fun g => g.status != .declaration || U' g.symbol).flatMap globalRoots ++
        ((rewriteProg N P).functions.toList.filter fun f => f.body.isSome || f.definition != .none || U' f.symbol).flatMap
          funRoots) = true := reachAll_mono (cs := P.composites) hr ?_
  · simp only [hr', ↓reduceIte]
  intro c hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter] at hc ⊢
  rcases hc with ⟨g', ⟨hg', hk⟩, hc⟩ | ⟨f, ⟨hf, hk⟩, hc⟩
  · obtain ⟨g, hg, hk₀, rfl⟩ := kept_rewrite hU hg' hk
    exact .inl ⟨g, ⟨hg, hk₀⟩, by rw [globalRoots_rewriteCommon] at hc; exact hc⟩
  · refine .inr ⟨f, ⟨hf, ?_⟩, hc⟩
    simp only [Bool.or_eq_true] at hk ⊢
    exact hk.imp id (hU _)

/-- A fold of arrays that appends `H x` at each entry has the members of
its start and of the entries' contributions. -/
theorem foldlA_mem {α β : Type} {S : Array β → α → Array β} {H : α → Array β} (h : ∀ acc x, S acc x = acc ++ H x) :
    ∀ (l : List α) (r : Array β) (b : β), b ∈ l.foldl S r ↔ b ∈ r ∨ ∃ x ∈ l, b ∈ H x
  | [], r, b => by simp
  | x :: l, r, b => by
    rw [List.foldl_cons, foldlA_mem h l (S r x) b, h]
    simp only [Array.mem_append, List.mem_cons, exists_eq_or_imp, or_assoc]

/-- The twin sites of the rewritten unit are among the unit's: a kept
rewritten entry has the location, name, type and (absent) initialiser of
the definition it was. -/
theorem twinHits_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) (bad ebad : Nat → Bool) {x : TwinHit}
    (hx : x ∈ twinHits bad ebad (rewriteProg N P) U') : x ∈ twinHits bad ebad P U := by
  let Hg (U : String → Bool) (g : GlobalVar) : Array TwinHit :=
    if g.status != .declaration || U g.symbol then
      siteHit bad ebad g.loc s!"the global '{g.name}'" g.type ++
      match g.init with
      | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ twinFull bad ebad e) #[]
      | none => #[]
    else #[]
  let Hf (U : String → Bool) (f : FunctionDecl) : Array TwinHit :=
    if f.body.isSome || f.definition != .none || U f.symbol then
      siteHit bad ebad f.loc s!"the result of '{f.name}'" f.type.ret ++
      f.type.params.foldl (fun acc q => acc ++ siteHit bad ebad f.loc s!"a parameter of '{f.name}'" q) #[] ++
      match f.body with
      | some b =>
        (b.params.toList.map (·.var) ++ b.locals.toList).foldl
          (fun acc v => acc ++ siteHit bad ebad v.loc s!"'{v.name}' in '{f.name}'" v.type) #[] ++
        twinStmt bad ebad b.body
      | none => #[]
    else #[]
  unfold twinHits at hx ⊢
  rw [Array.mem_append] at hx ⊢
  rcases hx with hx | hx
  · rw [foldlA_mem (H := Hg U') (fun acc g => by simp only [Hg]; split <;> (simp only [Array.append_assoc, Array.append_empty]; try rfl)) _ _ x] at hx
    rw [foldlA_mem (H := Hg U) (fun acc g => by simp only [Hg]; split <;> (simp only [Array.append_assoc, Array.append_empty]; try rfl)) _ _ x]
    rcases hx with hx | ⟨g', hg', hx⟩
    · simp at hx
    · simp only [Hg] at hx
      split at hx
      · rename_i hk
        obtain ⟨g, hg, hk₀, rfl⟩ := kept_rewrite hU hg' hk
        refine .inl (.inr ⟨g, hg, ?_⟩)
        simp only [Hg, hk₀, ↓reduceIte]
        rcases rewriteCommon_cases N g with e | ⟨-, e⟩ <;> rw [e] at hx <;> exact hx
      · simp at hx
  · rw [foldlA_mem (H := Hf U') (fun acc f => by simp only [Hf]; split <;> (simp only [Array.append_assoc, Array.append_empty]; try rfl)) _ _ x] at hx
    rw [foldlA_mem (H := Hf U) (fun acc f => by simp only [Hf]; split <;> (simp only [Array.append_assoc, Array.append_empty]; try rfl)) _ _ x]
    rcases hx with hx | ⟨f, hf, hx⟩
    · simp at hx
    · refine .inr (.inr ⟨f, hf, ?_⟩)
      simp only [Hf] at hx ⊢
      split at hx
      · rename_i hk
        have hk' : (f.body.isSome || f.definition != .none || U f.symbol) = true := by
          simp only [Bool.or_eq_true] at hk ⊢
          exact hk.imp id (hU _)
        simp only [hk', ↓reduceIte]; exact hx
      · simp at hx

theorem twinReject_ne (cs : Array Composite) (es : Array EnumInfo) (h : TwinHit) : (twinReject cs es h).rejections ≠ #[] := by
  unfold twinReject; exact reject_ne _ _ _

theorem checkTwins_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) (h : (checkTwins P U).rejections = #[]) :
    checkTwins (rewriteProg N P) U' = ok := by
  unfold checkTwins at h ⊢
  simp only [rewriteProg_composites, rewriteProg_enums] at h ⊢
  by_cases ht : (!(twinned P.composites).any id) = true
  · simp only [ht, ↓reduceIte]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [← Array.foldl_toList] at h ⊢
    have hstep := appStep_app (twinReject P.composites P.enums)
    have hnone : ∀ x, x ∉ twinHits ((twinned P.composites).getD · false) (fun _ => false) P U := by
      intro x hx
      exact twinReject_ne _ _ x (((foldl_rej hstep _ ok).1 h).2 x (Array.mem_toList_iff.2 hx))
    have he : (twinHits ((twinned P.composites).getD · false) (fun _ => false) (rewriteProg N P) U').toList = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx
      exact hnone x (twinHits_rewriteProg hU _ _ (Array.mem_toList_iff.1 hx))
    rw [he]; rfl

theorem enumFnReject_ne (es : Array EnumInfo) (h : TwinHit) : (enumFnReject es h).rejections ≠ #[] := by
  unfold enumFnReject; exact reject_ne _ _ _

theorem checkEnumFnSites_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) (h : (checkEnumFnSites P U).rejections = #[]) :
    checkEnumFnSites (rewriteProg N P) U' = ok := by
  unfold checkEnumFnSites at h ⊢
  simp only [rewriteProg_enums] at h ⊢
  by_cases he : P.enums.isEmpty = true
  · simp only [he, ↓reduceIte]
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [← Array.foldl_toList] at h ⊢
    have hstep := appStep_app (enumFnReject P.enums)
    have hnone : ∀ x, x ∉ twinHits (fun _ => false) (fun _ => true) P U := by
      intro x hx
      exact enumFnReject_ne _ x (((foldl_rej hstep _ ok).1 h).2 x (Array.mem_toList_iff.2 hx))
    have he : (twinHits (fun _ => false) (fun _ => true) (rewriteProg N P) U').toList = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx
      exact hnone x (twinHits_rewriteProg hU _ _ (Array.mem_toList_iff.1 hx))
    rw [he]; rfl

@[simp] theorem rewriteCommon_init (N : List String) (g : GlobalVar) : (C.rewriteCommon N g).init = g.init := by
  unfold C.rewriteCommon; split <;> rfl

@[simp] theorem rewriteCommon_type (N : List String) (g : GlobalVar) : (C.rewriteCommon N g).type = g.type := by
  unfold C.rewriteCommon; split <;> rfl

@[simp] theorem rewriteCommon_loc (N : List String) (g : GlobalVar) : (C.rewriteCommon N g).loc = g.loc := by
  unfold C.rewriteCommon; split <;> rfl

@[simp] theorem rewriteCommon_name (N : List String) (g : GlobalVar) : (C.rewriteCommon N g).name = g.name := by
  unfold C.rewriteCommon; split <;> rfl

@[simp] theorem rewriteCommon_align (N : List String) (g : GlobalVar) : (C.rewriteCommon N g).align = g.align := by
  unfold C.rewriteCommon; split <;> rfl

theorem confinedParam_rewriteProg (N : List String) (P : Program) :
    confinedParam (rewriteProg N P) = confinedParam P := rfl

/-- The decision-72 refusals of the rewritten unit (`checkD72`): a kept
rewritten entry has no initialiser, as before, and the twin sites are
among the unit's (`checkTwins_rewriteProg`). -/
theorem checkD72_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) (h : (checkD72 P U).rejections = #[]) :
    (checkD72 (rewriteProg N P) U').rejections = #[] := by
  let G (U : String → Bool) (g : GlobalVar) : Result :=
    if g.status != .declaration || U g.symbol then
      match g.init with
      | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ d72Expr P.composites (confinedParam P) e) ok
      | none => ok
    else ok
  have hstep : ∀ U, AppStep (fun acc g =>
      if g.status != .declaration || U g.symbol then
        match g.init with
        | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ d72Expr P.composites (confinedParam P) e) acc
        | none => acc
      else acc) (G U) := by
    intro U acc g
    simp only [G]
    split
    · split
      · exact foldl_rej_eq (appStep_app _) _ acc
      · simp only [rej_ok, refs_ok, Array.append_empty, and_self]
    · simp only [rej_ok, refs_ok, Array.append_empty, and_self]
  unfold checkD72 at h ⊢
  simp only [rej_app, Array.append_eq_empty_iff] at h ⊢
  refine ⟨⟨⟨⟨⟨?_, h.1.1.1.1.2⟩, h.1.1.1.2⟩, by rw [checkTwins_rewriteProg hU h.1.1.2]; rfl⟩,
    by simpa only [checkEnumTwins, rewriteProg_enums] using h.1.2⟩,
    by rw [checkEnumFnSites_rewriteProg hU h.2]; rfl⟩
  have h1 := h.1.1.1.1.1
  simp only [rewriteProg_composites, rewriteProg_enums, confinedParam_rewriteProg]
  simp only [rewriteProg, Array.toList_map, List.foldl_map]
  have hstep' : AppStep (fun acc g =>
      if (C.rewriteCommon N g).status != .declaration || U' (C.rewriteCommon N g).symbol then
        match (C.rewriteCommon N g).init with
        | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ d72Expr P.composites (confinedParam P) e) acc
        | none => acc
      else acc) (fun g => G U' (C.rewriteCommon N g)) := fun acc g => hstep U' acc (C.rewriteCommon N g)
  refine (foldl_sub (hstep U) hstep' (fun g hg => ?_) ok).1 h1
  by_cases hk : KeptAt U' (C.rewriteCommon N g) = true
  · have hk' : KeptAt U g = true := by
      rcases rewriteCommon_cases N g with e' | ⟨hc, -⟩
      · rw [e'] at hk; simp only [KeptAt, Bool.or_eq_true] at hk ⊢; exact hk.imp id (hU _)
      · simp only [KeptAt, isCommonDef_status hc]; rfl
    refine .inr ?_
    simp only [G, KeptAt] at hk hk' ⊢
    simp only [hk, hk', ↓reduceIte, rewriteCommon_init]
  · refine .inl ?_
    simp only [G, KeptAt] at hk ⊢
    simp only [hk, Bool.false_eq_true, ↓reduceIte]

theorem checkComps_rewriteProg {N : List String} {P : Program} {U U' : String → Bool}
    (hU : ∀ s, U' s = true → U s = true) {fl : Bool} (h : (checkComps P U fl).rejections = #[]) :
    (checkComps (rewriteProg N P) U' fl).rejections = #[] := by
  unfold checkComps at h ⊢
  simp only [rej_app, Array.append_eq_empty_iff] at h ⊢
  refine ⟨⟨?_, h.1.2⟩, by rw [checkLinkReach_rewriteProg hU h.2]; rfl⟩
  exact (keptFold_rewriteProg (N := N) (P := P) hU (F := compGlobal P.composites P.enums P.functions)
    (fun g _ => compGlobal_rewriteCommon _ _ _ N g) ok).1 h.1.1

theorem checkMayAlias_rewriteProg (N : List String) (P : Program) :
    checkMayAlias (rewriteProg N P) = checkMayAlias P := by
  unfold checkMayAlias
  simp only [rewriteProg_composites, rewriteProg_enums, rewriteProg_functions]
  congr 2
  simp only [rewriteProg, Array.toList_map, List.foldl_append, List.foldl_map, rewriteCommon_type,
    rewriteCommon_loc, rewriteCommon_name]

theorem stringsOk_rewriteProg (N : List String) (P : Program) : stringsOk (rewriteProg N P) = stringsOk P := by
  unfold stringsOk strOk
  simp only [declLinkage_rewriteProg, rewriteProg_strings]

theorem fenvPragmas_rewriteProg (N : List String) (fl : Bool) (P : Program) :
    fenvPragmas fl (rewriteProg N P) = fenvPragmas fl P := by
  cases fl <;> rfl

theorem checkNoreturn_rewriteProg (N : List String) (P : Program) :
    checkNoreturn (rewriteProg N P) = checkNoreturn P := rfl

theorem checkIncomplete_rewriteProg (N : List String) (P : Program) :
    checkIncomplete (rewriteProg N P) = checkIncomplete P := rfl

theorem volMemberRoot_rewriteProg (N : List String) (P : Program) (b : FunctionBody) (e : Expr) :
    volMemberRoot (rewriteProg N P) b e = volMemberRoot P b e := by
  unfold volMemberRoot
  split
  · rw [find_rewriteProg]
    cases P.globals.toList.find? _ <;> simp only [Option.map, rewriteCommon_type, rewriteCommon_name]
  · rfl
  · rfl

theorem checkVolMembers_rewriteProg (N : List String) (P : Program) :
    checkVolMembers (rewriteProg N P) = checkVolMembers P := by
  unfold checkVolMembers
  simp only [rewriteProg_functions, volMemberRoot_rewriteProg]

theorem checkVaTag_rewriteProg (N : List String) (P : Program) :
    checkVaTag (rewriteProg N P) = checkVaTag P := by
  unfold checkVaTag
  simp only [rewriteProg_composites, rewriteProg_enums]

/-- **The slice of the rewritten unit** (`Slice.checkAt`): no refusal
when the unit has none, for any names. -/
theorem checkAt_rewriteProg (N : List String) (fl : Bool) (P : Program) (h : checkAt fl P = #[]) :
    checkAt fl (rewriteProg N P) = #[] := by
  unfold checkAt at h ⊢
  simp only [Array.append_eq_empty_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htgt, hasm⟩, hdefs⟩, hdecls⟩, hcomps⟩, hstrs, hd72⟩, hinc⟩, hmay⟩, hvm⟩, hvt⟩ := h
  obtain ⟨hdefs', href⟩ := defsCheck_rewriteProg N fl P hdefs
  have hU : ∀ s, (defsCheck fl (rewriteProg N P)).refs.toList.contains s = true →
      (defsCheck fl P).refs.toList.contains s = true := by
    intro s hs
    simp only [List.contains_iff_mem, Array.mem_toList_iff] at hs ⊢
    exact href s hs
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hdefs'⟩, ?_⟩, checkComps_rewriteProg hU hcomps⟩, ?_, checkD72_rewriteProg hU hd72⟩,
    by rw [checkIncomplete_rewriteProg]; exact hinc⟩, by rw [checkMayAlias_rewriteProg]; exact hmay⟩,
    by rw [checkVolMembers_rewriteProg]; exact hvm⟩, by rw [checkVaTag_rewriteProg]; exact hvt⟩
  · simp only [rewriteProg_target, fenvPragmas_rewriteProg]; exact htgt
  · simp only [rewriteProg_functions, checkNoreturn_rewriteProg]
    exact hasm
  · -- The used declarations: a rewritten one is checked as the
    -- definition it was (`checkGlobal_rewriteCommon`), whose check the
    -- definitions' checks made.
    simp only [rej_app, Array.append_eq_empty_iff] at hdecls ⊢
    refine ⟨?_, ?_⟩
    · simp only [rewriteProg, Array.toList_map, List.foldl_map]
      have hG := (appStep_ite2 (fun g : GlobalVar => g.status == .declaration &&
        (defsCheck fl P).refs.toList.contains g.symbol) (fun g => checkGlobal P.enums g fl)
        (fun g => checkGlobalEnumStr P.composites P.enums g))
      have hG' := (appStep_ite2 (fun g : GlobalVar => (C.rewriteCommon N g).status == .declaration &&
        (defsCheck fl (rewriteProg N P)).refs.toList.contains (C.rewriteCommon N g).symbol)
        (fun g => checkGlobal P.enums (C.rewriteCommon N g) fl) (fun g => checkGlobalEnumStr (rewriteProg N P).composites (rewriteProg N P).enums (C.rewriteCommon N g)))
      refine foldl_rej_of hG hG' (l := P.globals.toList) rfl (fun g hg => ?_) hdecls.1
      rcases rewriteCommon_cases N g with e | ⟨hc, e⟩
      · refine .inr ⟨g, hg, fun h2 => ?_⟩
        rw [e]
        by_cases hk : (g.status == .declaration && (defsCheck fl (rewriteProg N P)).refs.toList.contains g.symbol) = true
        · have hk' : (g.status == .declaration && (defsCheck fl P).refs.toList.contains g.symbol) = true := by
            simp only [Bool.and_eq_true] at hk ⊢; exact ⟨hk.1, hU _ hk.2⟩
          simp only [hk', ↓reduceIte] at h2
          simp only [hk, ↓reduceIte]; exact h2
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl
      · -- The definition's own check, among the definitions' (`defsCheck`).
        have hdef : (checkGlobal P.enums g fl ++ checkGlobalEnumStr P.composites P.enums g).rejections = #[] := by
          unfold defsCheck at hdefs
          simp only [rej_app, Array.append_eq_empty_iff] at hdefs
          have := ((foldl_rej (appStep_ite2' (fun g : GlobalVar => g.status == .declaration)
            (fun g => checkGlobal P.enums g fl) (fun g => checkGlobalEnumStr P.composites P.enums g)) _ ok).1 hdefs.1.1).2 g hg
          rw [isCommonDef_status hc] at this
          exact this
        simp only [rej_app, Array.append_eq_empty_iff] at hdef
        refine .inl ?_
        split
        · simp only [rej_app, Array.append_eq_empty_iff, rewriteProg_composites, rewriteProg_enums, checkGlobalEnumStr_rewriteCommon]
          exact ⟨checkGlobal_rewriteCommon hdef.1, hdef.2⟩
        · rfl
    · simp only [rewriteProg_functions]
      have hF := appStep_ite (fun f : FunctionDecl => f.body.isNone && f.definition == .none &&
        (defsCheck fl P).refs.toList.contains f.symbol) (fun f => checkFunction P.enums f fl)
      have hF' := appStep_ite (fun f : FunctionDecl => f.body.isNone && f.definition == .none &&
        (defsCheck fl (rewriteProg N P)).refs.toList.contains f.symbol) (fun f => checkFunction P.enums f fl)
      refine foldl_rej_of hF hF' (l := P.functions.toList) rfl (fun f hf => .inr ⟨f, hf, fun h2 => ?_⟩) hdecls.2
      by_cases hk : (f.body.isNone && f.definition == .none &&
          (defsCheck fl (rewriteProg N P)).refs.toList.contains f.symbol) = true
      · have hk' : (f.body.isNone && f.definition == .none && (defsCheck fl P).refs.toList.contains f.symbol) = true := by
          simp only [Bool.and_eq_true] at hk ⊢; exact ⟨hk.1, hU _ hk.2⟩
        simp only [hk', ↓reduceIte] at h2
        simp only [hk, ↓reduceIte]; exact h2
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; rfl
  · unfold checkStrings at hstrs ⊢
    rw [stringsOk_rewriteProg]; exact hstrs

end Slice

/-! ### Bounds, names, the typing facts, scoping -/

section Rest

theorem rewriteProg_globals_toList (N : List String) (P : Program) :
    (rewriteProg N P).globals.toList = P.globals.toList.map (C.rewriteCommon N) := by
  simp [rewriteProg]

theorem kept_rewrite_usedSyms {N : List String} {P : Program} {g' : GlobalVar}
    (hg : g' ∈ (rewriteProg N P).globals.toList)
    (hk : (g'.status != .declaration || (C.usedSyms (rewriteProg N P)).contains g'.symbol) = true) :
    ∃ g ∈ P.globals.toList, (g.status != .declaration || (C.usedSyms P).contains g.symbol) = true ∧
      g' = C.rewriteCommon N g :=
  kept_rewrite (U := fun s => (C.usedSyms P).contains s) (U' := fun s => (C.usedSyms (rewriteProg N P)).contains s)
    (fun s h => by rw [usedSyms_rewriteProg] at h; exact h) hg hk

/-- `Bounds.checkGlobal` of a rewritten entry refuses nothing or what
the definition's refused: its type and (absent) initialiser are the
definition's. -/
theorem bounds_checkGlobal_rewriteCommon (N : List String) (P : Program) (g : GlobalVar) :
    Frontend.Bounds.checkGlobal (rewriteProg N P) (C.rewriteCommon N g) = #[] ∨
      Frontend.Bounds.checkGlobal (rewriteProg N P) (C.rewriteCommon N g) = Frontend.Bounds.checkGlobal P g := by
  rcases rewriteCommon_cases N g with e | ⟨hc, e⟩
  · refine .inr ?_
    rw [e]; unfold Frontend.Bounds.checkGlobal; rw [usedSyms_rewriteProg]; rfl
  · unfold Frontend.Bounds.checkGlobal
    rw [usedSyms_rewriteProg]
    by_cases hk : ((C.rewriteCommon N g).status != .declaration || (C.usedSyms P).contains (C.rewriteCommon N g).symbol) = true
    · refine .inr ?_
      have hk' : (g.status != .declaration || (C.usedSyms P).contains g.symbol) = true := by
        rw [isCommonDef_status hc]; rfl
      simp only [hk, hk', ↓reduceIte, rewriteCommon_type, rewriteCommon_init, rewriteCommon_loc, rewriteCommon_name,
        rewriteProg_composites, rewriteProg_enums]
    · exact .inl (by simp only [hk, Bool.false_eq_true, ↓reduceIte])

theorem bounds_checkAlign_rewriteCommon (N : List String) (g : GlobalVar) :
    Frontend.Bounds.checkAlign (C.rewriteCommon N g) = Frontend.Bounds.checkAlign g := by
  unfold Frontend.Bounds.checkAlign; simp only [rewriteCommon_align, rewriteCommon_loc, rewriteCommon_name]

theorem bounds_rewriteProg (N : List String) (P : Program) (h : Frontend.Bounds.check P = #[]) :
    Frontend.Bounds.check (rewriteProg N P) = #[] := by
  unfold Frontend.Bounds.check at h ⊢
  simp only [Array.append_eq_empty_iff] at h ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [usedSyms_rewriteProg]; exact h.1.1
  · apply Array.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    rw [rewriteProg_globals_toList, List.foldl_map,
      foldlA_mem (H := fun g => Frontend.Bounds.checkGlobal (rewriteProg N P) (C.rewriteCommon N g)) (fun _ _ => rfl)]
      at hx
    rcases hx with hx | ⟨g, hg, hx⟩
    · simp at hx
    · have h1 := h.1.2
      rw [Array.eq_empty_iff_forall_not_mem] at h1
      refine h1 x ((foldlA_mem (H := Frontend.Bounds.checkGlobal P) (fun _ _ => rfl) _ _ x).2 (.inr ⟨g, hg, ?_⟩))
      rcases bounds_checkGlobal_rewriteCommon N P g with e | e
      · rw [e] at hx; simp at hx
      · rw [e] at hx; exact hx
  · simp only [rewriteProg_globals_toList, List.foldl_map, bounds_checkAlign_rewriteCommon]
    exact h.2

theorem staticSyms_rewriteProg (N : List String) (P : Program) :
    Frontend.Names.staticSyms (rewriteProg N P) = Frontend.Names.staticSyms P := by
  unfold Frontend.Names.staticSyms
  rw [rewriteProg_globals_toList, List.filter_map, List.map_map]
  have : (Frontend.Names.blockStatic ∘ C.rewriteCommon N) = Frontend.Names.blockStatic := by
    funext g
    rcases rewriteCommon_cases N g with e | ⟨hc, e⟩
    · simp only [Function.comp_def, e]
    · simp only [Function.comp_def, e, Frontend.Names.blockStatic, isCommonDef_linkage hc]; rfl
  rw [this]
  congr 1
  funext g; simp

theorem symOk_rewriteProg (N : List String) (P : Program) :
    Frontend.Names.symOk (rewriteProg N P) = Frontend.Names.symOk P := by
  funext x; unfold Frontend.Names.symOk; rw [staticSyms_rewriteProg]

theorem allSyms_rewriteProg (N : List String) (P : Program) :
    Frontend.Names.allSyms (rewriteProg N P) = Frontend.Names.allSyms P := by
  unfold Frontend.Names.allSyms
  rw [rewriteProg_globals_toList, List.map_map]
  congr 1
  apply List.map_congr_left; intro g _; simp

theorem initSyms_rewriteCommon (N : List String) (g : GlobalVar) :
    Frontend.Names.initSyms (C.rewriteCommon N g) = Frontend.Names.initSyms g := by
  rcases rewriteCommon_cases N g with e | ⟨hc, e⟩
  · rw [e]
  · rw [e]; simp [Frontend.Names.initSyms, isCommonDef_init hc]

/-- The rewritten unit's names are among the unit's. -/
theorem names_rewriteProg (N : List String) (P : Program) {x : String × SrcPos}
    (hx : x ∈ Frontend.Names.names (rewriteProg N P)) : x ∈ Frontend.Names.names P := by
  unfold Frontend.Names.names at hx ⊢
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hx ⊢
  rcases hx with ⟨g', hg', hx⟩ | ⟨f, hf, hx⟩
  · unfold Frontend.Names.keptGlobals at hg'
    obtain ⟨hg'm, hk⟩ := List.mem_filter.1 hg'
    obtain ⟨g, hg, hk₀, rfl⟩ := kept_rewrite_usedSyms hg'm hk
    refine .inl ⟨g, List.mem_filter.2 ⟨hg, hk₀⟩, ?_⟩
    simpa [initSyms_rewriteCommon, Frontend.Names.isLit] using hx
  · refine .inr ⟨f, ?_, hx⟩
    unfold Frontend.Names.keptFunctions at hf ⊢
    rw [usedSyms_rewriteProg] at hf
    exact hf

theorem names_check_rewriteProg (N : List String) (P : Program) (h : Frontend.Names.check P = #[]) :
    Frontend.Names.check (rewriteProg N P) = #[] := by
  unfold Frontend.Names.check at h ⊢
  simp only [Array.append_eq_empty_iff] at h ⊢
  refine ⟨?_, by rw [allSyms_rewriteProg]; exact h.2⟩
  have h1 := congrArg Array.toList (Array.map_eq_empty_iff.1 h.1)
  simp only [List.filter_eq_nil_iff, Bool.not_eq_true'] at h1
  apply Array.map_eq_empty_iff.2
  apply Array.toList_inj.1
  simp only [List.filter_eq_nil_iff, Bool.not_eq_true', symOk_rewriteProg]
  exact fun x hx => h1 x (names_rewriteProg N P hx)

theorem func_rewriteProg (N : List String) (T : Target) (P : Program) (f : FunctionDecl) (b : FunctionBody)
    (fl vla vol ao bf mo : Bool) :
    Frontend.Typed.func T (rewriteProg N P) f b fl vla vol ao bf mo = Frontend.Typed.func T P f b fl vla vol ao bf mo := by
  have hs : ∀ (vars : List LocalVar) ret s fl vl vo ao bf mo,
      Frontend.Typed.stmt { T, P := rewriteProg N P, vars } ret s fl vl vo ao bf mo = Frontend.Typed.stmt { T, P, vars } ret s fl vl vo ao bf mo :=
    fun vars => stmt_ctxRw N { T, P, vars }
  have hm : ∀ fl vo, Frontend.Typed.defRetMemOk T (rewriteProg N P) f b fl vo = Frontend.Typed.defRetMemOk T P f b fl vo :=
    fun _ _ => rfl
  cases fl <;> cases vla <;> simp only [Frontend.Typed.func, hs, hm, rewriteProg_composites, rewriteProg_enums] <;> rfl

theorem typed_rewriteProg (N : List String) (fl : Bool) (P : Program) {vla vol am bf mo : Bool}
    (h : Frontend.Typed.checkAt fl P vla vol am bf mo = true) :
    Frontend.Typed.checkAt fl (rewriteProg N P) vla vol am bf mo = true := by
  unfold Frontend.Typed.checkAt at h ⊢
  unfold Frontend.Typed.usedDeclsOk at h ⊢
  simp only [Bool.and_eq_true, rewriteProg_functions, usedSyms_rewriteProg, func_rewriteProg, rewriteProg_composites, rewriteProg_enums]
    at h ⊢
  refine ⟨⟨⟨h.1.1.1, ?_⟩, h.1.2⟩, h.2⟩
  have h3 := h.1.1.2
  rw [List.all_eq_true] at h3 ⊢
  intro g' hg'
  obtain ⟨hg'm, hk⟩ := List.mem_filter.1 hg'
  obtain ⟨g, hg, hk₀, rfl⟩ := kept_rewrite_usedSyms hg'm (by rw [usedSyms_rewriteProg]; exact hk)
  rw [rewriteCommon_type]
  exact h3 g (List.mem_filter.2 ⟨hg, hk₀⟩)

theorem scoped_rewriteProg (N : List String) (P : Program) :
    Proof.Progress.Scoped.check (rewriteProg N P) = Proof.Progress.Scoped.check P := rfl

/-- **The intake of the rewritten unit** (A2): the rewritten unit passes
the intake at the flag whenever the unit does, for any names. -/
theorem sourceCheckAt_rewriteProg {am mem : Bool} (N : List String) {fl vo : Bool} {P : Program} (h : sourceCheckAt ⟨fl, vo, false, am, mem⟩ P bf = .ok ()) :
    sourceCheckAt ⟨fl, vo, false, am, mem⟩ (rewriteProg N P) bf = .ok () := by
  unfold sourceCheckAt sourceRejectionsAt at h ⊢
  simp only at h ⊢
  by_cases he : (Frontend.Slice.checkAt fl P ++ Frontend.Bounds.check P ++ Frontend.Names.check P).isEmpty = true
  · simp only [he, ↓reduceIte] at h
    have hty : (Frontend.Typed.checkAt fl P false vo am bf && Proof.Progress.Scoped.check P) = true := by
      by_cases ht : (Frontend.Typed.checkAt fl P false vo am bf && Proof.Progress.Scoped.check P) = true
      · exact ht
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h; cases h
    rw [Array.isEmpty_iff, Array.append_eq_empty_iff, Array.append_eq_empty_iff] at he
    have he' : (Frontend.Slice.checkAt fl (rewriteProg N P) ++ Frontend.Bounds.check (rewriteProg N P) ++
        Frontend.Names.check (rewriteProg N P)).isEmpty = true := by
      rw [Array.isEmpty_iff, Array.append_eq_empty_iff, Array.append_eq_empty_iff]
      exact ⟨⟨checkAt_rewriteProg N fl P he.1.1, bounds_rewriteProg N P he.1.2⟩, names_check_rewriteProg N P he.2⟩
    rw [Bool.and_eq_true] at hty
    have hty' : (Frontend.Typed.checkAt fl (rewriteProg N P) false vo am bf && Proof.Progress.Scoped.check (rewriteProg N P)) = true := by
      rw [Bool.and_eq_true, scoped_rewriteProg]; exact ⟨typed_rewriteProg N fl P hty.1, hty.2⟩
    simp only [he', hty', ↓reduceIte]
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; cases h

end Rest

end VerifiedCC.Proof.Lower
