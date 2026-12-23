/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.IR.Lc.Sem
import VerifiedCCSpec.C.Commons

/-!
# Lowering commutes with the commons' rewrites

docs/design/COMMONS.md, section 3, *The startup reading of the
intermediate program*: the refinement statements read the linked source
`srcAt`, whose rewrites (`C.Linked.rewriteCommons`, through
`dropShadowedCommons` and `overrideCommons`) make some common definitions
retained declarations. This file defines the same rewrites of the
lowered units (`Lc.Unit.rewriteCommons`: a common global's `init`
dropped and its `common` mark cleared, its symbol kept), for the
refinement proof at `srcAt` to come (the current `Lower.correct` still
relates the unrewritten lowered units to `srcOf`), and proves that
lowering commutes with them, unit by unit:

* `global_rewriteCommon`: lowering a rewritten global is rewriting the
  lowered one;
* `view_rewriteProg`: the rewrite keeps the unit's view (`Program.view`),
  so its functions lower alike (by `congrArg`, `Lower.UnitView`);
* `unit_rewriteCommons`: lowering the rewritten unit, keeping the
  declarations the rewrite retains (`Lower.unit`'s `keep`, as
  `C.Linked.retained` keeps them for `C.unitSyms`), is rewriting the
  lowered unit. Its symbols, and so the order and numbering of the
  linked IR's blocks, are unchanged (`syms_rewriteCommons`); what a
  rewritten symbol's block holds at startup is then the winning
  definition's, or the environment's.

The premise `OneEntry` asks that every entry of a rewritten common's
symbol be rewritten too, which holds for units with one entry per
symbol (the frontend merges a unit's declarations of one entity):
retention is by symbol (`C.Linked.rewriteCommons`), so in a unit with
another entry of the symbol, an unused declaration say, retaining the
common also keeps that entry. That entry, excluded before, then enters
the unit's list of symbols and can change where a linked symbol first
occurs, and so the block numbering.
-/

namespace VerifiedCC.IR.Lc

/-- A common global of external linkage whose name is in `names`, made a
declaration of it: no initialiser, not common (`C.rewriteCommon`'s
lowering). Every other global is unchanged. -/
def rewriteCommon (names : List String) (g : Global) : Global :=
  if g.common && !g.name.internal && names.contains g.name.name then { g with init := none, common := false } else g

/-- **The linked IR's rewrite of the commons of `names`**
(`C.Linked.rewriteCommons`): each common global of external linkage
whose name is in `names` becomes a declaration. The unit's symbols are
kept, so the blocks keep their order and numbering. -/
def Unit.rewriteCommons (names : List String) (U : Unit) : Unit :=
  { U with globals := U.globals.map (rewriteCommon names) }

/-- The rewrite keeps the linked units' symbols, and so the order and
numbering of their blocks. -/
theorem syms_rewriteCommons (names : List String) (us : List Unit) :
    syms (us.map (Unit.rewriteCommons names)) = syms us := by
  simp only [syms, List.zipIdx_map, List.flatMap_map]
  rfl

end VerifiedCC.IR.Lc

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile

/-- The unit with the common definitions of `names` made declarations of
them (`C.Linked.rewriteCommons`' rewrite of one unit). -/
def rewriteProg (names : List String) (P : Program) : Program :=
  { P with globals := P.globals.map (C.rewriteCommon names) }

/-- Whether the rewrite changes the entry: a common definition of a name
in `names`. -/
abbrev Rewritten (names : List String) (g : GlobalVar) : Bool := g.isCommonDef && names.contains g.symbol

/-- **Every entry of a rewritten symbol is rewritten**: an entry of the
symbol of a common definition the rewrite changes is changed too. One
entry per symbol is a sufficient condition. -/
def OneEntry (names : List String) (P : Program) : Prop :=
  ∀ g ∈ P.globals.toList, g.symbol ∈ C.commonsOf names P → Rewritten names g = true

theorem rewriteCommon_of_not {names : List String} {g : GlobalVar} (h : Rewritten names g = false) :
    C.rewriteCommon names g = g := by
  unfold C.rewriteCommon
  rw [show (g.isCommonDef && names.contains g.symbol) = false from h]; rfl

theorem rewriteCommon_of {names : List String} {g : GlobalVar} (h : Rewritten names g = true) :
    C.rewriteCommon names g = { g with status := .declaration, common := false } := by
  unfold C.rewriteCommon
  rw [show (g.isCommonDef && names.contains g.symbol) = true from h]; rfl

@[simp] theorem rewriteCommon_symbol (names : List String) (g : GlobalVar) :
    (C.rewriteCommon names g).symbol = g.symbol := by
  unfold C.rewriteCommon; split <;> rfl

@[simp] theorem rewriteCommon_linkage (names : List String) (g : GlobalVar) :
    (C.rewriteCommon names g).linkage = g.linkage := by
  unfold C.rewriteCommon; split <;> rfl

@[simp] theorem rewriteCommon_attrs (names : List String) (g : GlobalVar) :
    (C.rewriteCommon names g).attrs = g.attrs := by
  unfold C.rewriteCommon; split <;> rfl

theorem isCommonDef_init {g : GlobalVar} (h : g.isCommonDef = true) : g.init = none := by
  unfold GlobalVar.isCommonDef at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2

theorem isCommonDef_status {g : GlobalVar} (h : g.isCommonDef = true) : g.status = .tentative := by
  unfold GlobalVar.isCommonDef at h
  simp only [Bool.and_eq_true] at h
  have := h.1.1.2; revert this; cases g.status <;> decide

theorem isCommonDef_linkage {g : GlobalVar} (h : g.isCommonDef = true) : g.linkage = .external := by
  unfold GlobalVar.isCommonDef at h
  simp only [Bool.and_eq_true] at h
  have := h.1.1.1; revert this; cases g.linkage <;> decide

/-! ### The unit's view and used symbols -/

theorem declLinkage_rewriteProg (names : List String) (P : Program) :
    C.declLinkage (rewriteProg names P) = C.declLinkage P := by
  funext s
  unfold C.declLinkage
  simp only [rewriteProg, Array.toList_map, List.find?_map]
  have : ((fun g : GlobalVar => g.symbol == s) ∘ C.rewriteCommon names) = fun g => g.symbol == s := by
    funext g; simp
  rw [this]
  cases P.globals.toList.find? (·.symbol == s) <;> simp

/-- **The rewrite keeps the view of the unit** its functions' lowering
reads (`Lower.UnitView`). -/
theorem view_rewriteProg (names : List String) (P : Program) : (rewriteProg names P).view = P.view := by
  simp only [Program.view, declLinkage_rewriteProg]; rfl

/-- The rewrite keeps the symbols the unit uses: a rewritten entry has no
initialiser before or after. -/
theorem usedSyms_rewriteProg (names : List String) (P : Program) :
    C.usedSyms (rewriteProg names P) = C.usedSyms P := by
  unfold C.usedSyms
  simp only [rewriteProg, Array.toList_map, List.flatMap_map]
  congr 1
  unfold List.flatMap; congr 1
  apply List.map_congr_left
  intro g _
  cases hr : Rewritten names g
  · rw [rewriteCommon_of_not hr]
  · rw [rewriteCommon_of hr]
    simp [isCommonDef_init (Bool.and_eq_true_iff.mp hr).1]

theorem mem_commonsOf {names : List String} {P : Program} {g : GlobalVar} (hg : g ∈ P.globals.toList)
    (hr : Rewritten names g = true) : g.symbol ∈ C.commonsOf names P := by
  unfold C.commonsOf
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hg, hr⟩)

/-- The unit's filter of the globals that are symbols (defined, used or
retained), at the keep list `keep`. -/
abbrev Kept (P : Program) (keep : List String) (g : GlobalVar) : Bool :=
  g.status != .declaration || (C.usedSyms P).contains g.symbol || keep.contains g.symbol

/-- **The rewrite keeps the kept globals**, with the rewritten entries
retained: the rewritten unit's kept entries are the rewrites of the
unit's. -/
theorem filter_rewriteProg {names : List String} {P : Program} (h : OneEntry names P) (keep : List String) :
    (rewriteProg names P).globals.toList.filter (Kept (rewriteProg names P) (keep ++ C.commonsOf names P)) =
      (P.globals.toList.filter (Kept P keep)).map (C.rewriteCommon names) := by
  simp only [rewriteProg, Array.toList_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro g hg
  have hu := usedSyms_rewriteProg names P
  simp only [rewriteProg] at hu
  simp only [Function.comp_def, Kept, hu, rewriteCommon_symbol, List.contains_append]
  cases hr : Rewritten names g
  · rw [rewriteCommon_of_not hr]
    have hc : (C.commonsOf names P).contains g.symbol = false := by
      rw [List.contains_eq_any_beq, List.any_eq_false]
      intro x hx e
      rw [beq_iff_eq] at e
      subst e
      rw [h g hg hx] at hr; cases hr
    rw [hc, Bool.or_false]
  · have hc : (C.commonsOf names P).contains g.symbol = true :=
      List.elem_eq_true_of_mem (mem_commonsOf hg hr)
    rw [rewriteCommon_of hr]
    simp only [hc, Bool.or_true]
    rw [isCommonDef_status (Bool.and_eq_true_iff.mp hr).1]
    rfl

/-! ### One global -/

/-- **Lowering a rewritten global is rewriting the lowered one.** A
common definition is lowered as `common` with its zeros (`Lower.global`)
and its read-only flag a declaration's, so dropping its `init` and its
mark gives the lowering of the declaration it is rewritten to (which
`Lower.constCommonCheck`, refusing only common definitions, passes). -/
theorem global_rewriteCommon (T : Target) (cs : Array Composite) (es : Array EnumInfo) (names : List String) {g : GlobalVar}
    {y : Lc.Global} (h : Lower.global T cs es g = .ok y) :
    Lower.global T cs es (C.rewriteCommon names g) = .ok (Lc.rewriteCommon names y) := by
  unfold Lower.global at h
  cases hc : Lower.constCommonCheck g with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
  cases hv : (if C.hasVolatile g.type && !volScopeB constCoverFuel g.type then none else some ()) with
  | none => rw [hc, hv] at h; simp [Lower.liftOpt, bind, Except.bind] at h
  | some _ =>
    cases hs : C.objSize T cs es g.type.ty with
    | none => rw [hc, hv, hs] at h; simp [Lower.liftOpt, bind, Except.bind] at h
    | some n =>
        rw [hc, hv, hs] at h
        simp only [Lower.liftOpt, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases hr : Rewritten names g
        · rw [rewriteCommon_of_not hr]
          unfold Lower.global
          simp only [hv, hs, hc, Lower.liftOpt, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
          simp only [Lc.rewriteCommon]
          have : (g.isCommonDef && !(Lower.refOf g.symbol g.linkage).internal &&
              names.contains (Lower.refOf g.symbol g.linkage).name) = false := by
            simp only [Rewritten, Bool.and_eq_false_iff] at hr
            rcases hr with h | h
            · simp [h]
            · simp only [Lower.refOf]; rw [h, Bool.and_false]
          rw [this]; rfl
        · rw [rewriteCommon_of hr]
          have hcd := (Bool.and_eq_true_iff.mp hr).1
          have hn := (Bool.and_eq_true_iff.mp hr).2
          have hc' : Lower.constCommonCheck { g with status := .declaration, common := false } = .ok () := by
            simp [Lower.constCommonCheck, GlobalVar.isCommonDef]
          unfold Lower.global
          simp only [hv, hs, hc', Lower.liftOpt, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
          simp only [Lc.rewriteCommon, hcd, isCommonDef_linkage hcd, isCommonDef_status hcd, Lower.refOf]
          simp (config := { decide := true }) only [Bool.and_true, hn,
            Bool.true_and, ite_true, GlobalVar.isCommonDef, Bool.false_and, Bool.and_false]
          rw [show (DefStatus.declaration == DefStatus.declaration) = true from rfl]; simp

/-! ### The unit -/

@[simp] theorem rewriteProg_composites (names : List String) (P : Program) :
    (rewriteProg names P).composites = P.composites := rfl
@[simp] theorem rewriteProg_enums (names : List String) (P : Program) :
    (rewriteProg names P).enums = P.enums := rfl
@[simp] theorem rewriteProg_functions (names : List String) (P : Program) :
    (rewriteProg names P).functions = P.functions := rfl
@[simp] theorem rewriteProg_strings (names : List String) (P : Program) :
    (rewriteProg names P).strings = P.strings := rfl
@[simp] theorem rewriteProg_target (names : List String) (P : Program) :
    (rewriteProg names P).target = P.target := rfl

/-- Lowering the rewritten globals, one by one, is rewriting the lowered
ones (`global_rewriteCommon`). -/
theorem mapM_global_rewriteCommon (T : Target) (cs : Array Composite) (es : Array EnumInfo) (names : List String) :
    ∀ (l : List GlobalVar) (gs : List Lc.Global), l.mapM (Lower.global T cs es) = .ok gs →
      (l.map (C.rewriteCommon names)).mapM (Lower.global T cs es) = .ok (gs.map (Lc.rewriteCommon names))
  | [], gs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | g :: l, gs, h => by
    simp only [List.mapM_cons, List.map_cons] at h ⊢
    cases hg : Lower.global T cs es g with
    | error e => rw [hg] at h; cases h
    | ok x =>
      cases hl : l.mapM (Lower.global T cs es) with
      | error e => rw [hg, hl] at h; cases h
      | ok xs =>
        rw [hg, hl] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [global_rewriteCommon T cs es names hg, mapM_global_rewriteCommon T cs es names l xs hl]
        rfl

/-- The rewrite keeps the unit's symbols (`Lower.unitRefs`), with the
rewritten entries retained. -/
theorem unitRefs_rewriteProg {names : List String} {P : Program} (h : OneEntry names P) (keep : List String) :
    Lower.unitRefs (rewriteProg names P) (keep ++ C.commonsOf names P) = Lower.unitRefs P keep := by
  have hf := filter_rewriteProg h keep
  unfold Lower.unitRefs
  rw [hf, usedSyms_rewriteProg, List.map_map]
  congr 2
  funext g; simp

theorem visAttrs_rewriteProg (names : List String) (P : Program) :
    Lower.visAttrs (rewriteProg names P) = Lower.visAttrs P := by
  unfold Lower.visAttrs
  simp only [rewriteProg, Array.toList_map, List.filterMap_map]
  congr 2
  funext g; simp

theorem rewriteCommon_strGlobal (names : List String) (T : Target) (d : StringData) :
    Lc.rewriteCommon names (Lower.strGlobal T d) = Lower.strGlobal T d := rfl

/-- **Lowering commutes with the rewrite of a unit**: lowering the
rewritten unit, retaining its rewritten entries (`keep`), is rewriting
the lowered unit. -/
theorem unit_rewriteCommons {T : Target} {P : Program} {fl : Bool} {keep names : List String}
    {U : Lc.Unit} (hU : Lower.unit T P fl keep = .ok U) (h : OneEntry names P) :
    Lower.unit T (rewriteProg names P) fl (keep ++ C.commonsOf names P) = .ok (U.rewriteCommons names) := by
  have hf := filter_rewriteProg h keep
  unfold Lower.unit at hU ⊢
  rw [unitRefs_rewriteProg h, hf, usedSyms_rewriteProg, view_rewriteProg, visAttrs_rewriteProg]
  simp only [rewriteProg_composites, rewriteProg_enums, rewriteProg_functions, rewriteProg_strings, rewriteProg_target]
  cases hg : (P.globals.toList.filter fun g =>
      g.status != .declaration || (C.usedSyms P).contains g.symbol || keep.contains g.symbol).mapM
        (Lower.global T P.composites P.enums) with
  | error e => rw [hg] at hU; cases hU
  | ok gs =>
    rw [hg] at hU
    rw [mapM_global_rewriteCommon T P.composites P.enums names _ gs hg]
    simp only [bind, Except.bind] at hU ⊢
    split at hU
    · cases hU
    · simp only [pure, Except.pure, Except.ok.injEq] at hU ⊢
      subst hU
      simp only [Lc.Unit.rewriteCommons, List.map_append, List.map_map, Function.comp_def,
        rewriteCommon_strGlobal]

end VerifiedCC.Proof.Lower
