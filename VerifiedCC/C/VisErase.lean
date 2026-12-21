/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkAttrs

/-!
# Visibility attributes resolve away (#245)

`C.Linked.WF` admits the `visibility("default")` and
`visibility("hidden")` attributes (`SymbolAttrs.visOnly`). This file
proves that, under the premises below, symbol resolution
(`Linked.resolveWith`) computes the same units whether the attributes
are there or erased. It does read whether an entry has attributes:
`Linked.plain` (no attribute but on inert declarations, no common
symbol, no inline-only definition) selects a resolution that keeps the
units as they are, so the theorems assume the units are not plain (a
plain unit with an inert attributed declaration keeps the attribute):

* `resolveWith_visOnly`: units whose primary entries' attributes (the
  `attrs` of `Program.globals` and `Program.functions`) are a
  visibility at most (`Linked.VisOnly`), with no inline-only definition
  and their flattened initialisers' zero runs merged (as the frontend
  makes them), that are not `Linked.plain`, resolve with every choice to
  the units with those attributes erased (`eraseAttrs`), in an
  environment where `Linked.nullSym` is false of every name: one that
  marks no name undefined (`LinkEnv.undefined`) unless it overrides it
  or a unit defines it, whether or not a unit refers to the name. The
  semantics' own environment is one (`nullSym_plain`); one that marks undefined
  a name it does not override and no unit defines is not, and the theorem
  says nothing of it.
  That `resolveWith` computes the erasure does not make it a resolution:
  `Linked.Resolves` also needs `ResolveOK`, which reads the environment
  (`envStrong`, say: an environment overriding a strong definition of
  the units has no resolution of them). The other attribute fields of a unit (`ownAttrs`,
  `sharedGlobals`, `sharedFunctions`) are not erased, and `VisOnly`
  says nothing of them;
* `resolves_visOnly_iff`: such units' resolutions are their erasure
  exactly when some choice meets `Linked.ResolveOK`, which states
  obligations of its own (the symbols' spellings and the linker's names,
  `symSpell`, `ldAssign`, `ldRefs`, which `Linked.WF` does not state).

That is a statement about resolution. The semantics through resolution
(`openLTSA`, `closedLTSA`) runs the erasure when `ResolveOK` holds; its
start states have premises of their own beyond resolution (`closedInitA`
also asks `Linked.noInlineMain`, whose full condition is more than no
inline-only `main`: no `inline` or `_Noreturn` on `main`, nor an
external assembler symbol `main` under another C name; a definition of
`main`; and an
environment that does not override it; `openInit` asks for
`Linked.WF`, whose `visDef` reads the visibility), which this file does
not relate to the erasure's, and a link with no resolution has no start
state. Visibility therefore decides whether a link is admitted
(`WF.visDef`, `ResolveOK.visDef`); once admitted, the steps and
`ExportReach` do not read it.

A link whose only attributes are on declarations of no symbol of the
link can be `Linked.plain`; `resolveWith` returns it, attributes and
all, in every environment, and in `LinkEnv.plain` that is its only
resolution (`resolves_plain`). -/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A reference map that rewrites nothing. -/
structure RefMap.Triv (r : RefMap) : Prop where
  ren : ∀ s, r.ren s = s
  null : ∀ s, r.null s = false
  callee : ∀ p f, r.callee p f = none

mutual
theorem nullArr_triv {r : RefMap} (hr : r.Triv) (e : Ast.Expr) : nullArr r e = false := by
  unfold nullArr
  split
  · exact hr.null _
  · exact nullAddr_triv hr _
  · rfl
termination_by SizeOf.sizeOf e

theorem nullAddr_triv {r : RefMap} (hr : r.Triv) (e : Ast.Expr) : nullAddr r e = false := by
  unfold nullAddr
  split
  · exact nullArr_triv hr _
  · exact nullAddr_triv hr _
  · exact nullAddr_triv hr _
  · rfl
termination_by SizeOf.sizeOf e
end

mutual
theorem mapExpr_triv {r : RefMap} (hr : r.Triv) : ∀ e : Ast.Expr, mapExpr r e = e
  | .mk n ty cat loc => by
    unfold mapExpr
    split
    · next s _ _ _ h => simp only [hr.null, hr.ren, Bool.false_eq_true, ite_false]; cases h; rfl
    · next h =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Ast.Expr.mk.inj h
      rw [mapNode_triv hr loc n]

theorem mapNode_triv {r : RefMap} (hr : r.Triv) (loc : SrcPos) : ∀ n : ExprNode, mapNode r loc n = n
  | .var v => by simp only [mapNode]
  | .intConst v => by simp only [mapNode]
  | .floatConst v => by simp only [mapNode]
  | .complexConst a b => by simp only [mapNode]
  | .stringLit s => by simp only [mapNode]
  | .sizeofType t v e => by simp only [mapNode]
  | .alignofType t v e => by simp only [mapNode]
  | .vlaSizeof t e => by simp only [mapNode, mapExpr_triv hr e]
  | .conv k e a b _ => by
      cases k <;> simp only [mapNode, mapExpr_triv hr e, nullArr_triv hr e, Bool.false_eq_true, ite_false]
  | .unary o k e => by simp only [mapNode, mapExpr_triv hr e]
  | .logNot e => by simp only [mapNode, mapExpr_triv hr e]
  | .arith o k a b f => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .cmp o k a b f => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .ptrAdd a b n s => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .ptrDiff a b n => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .vmPtrAdd a b c s => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b, mapExpr_triv hr c]
  | .vmPtrDiff a b c => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b, mapExpr_triv hr c]
  | .vlaBoundExpr x a b => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .vmPtrCompoundAssign a b c d => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b, mapExpr_triv hr c]
  | .vmPtrIncDec p i a b => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .logAnd a b => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .logOr a b => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .cond a b c => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b, mapExpr_triv hr c]
  | .comma a b => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .deref e s => by simp only [mapNode, mapExpr_triv hr e]
  | .addrOf e => by simp only [mapNode, mapExpr_triv hr e]
  | .member e c i => by simp only [mapNode, mapExpr_triv hr e]
  | .bitField e c i => by simp only [mapNode, mapExpr_triv hr e]
  | .complexPart i e => by simp only [mapNode, mapExpr_triv hr e]
  | .assign a b => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .compoundAssign o k a b t c₁ c₂ f => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .ptrCompoundAssign a b n s => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .intPtrAddAssign a b n k => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .incDec p i e k t f => by simp only [mapNode, mapExpr_triv hr e]
  | .ptrIncDec p i e n => by simp only [mapNode, mapExpr_triv hr e]
  | .call fn args fty gen => by
      cases hd : directCallee fn <;>
        simp only [mapNode, hd, Option.bind_none, Option.bind_some, hr.callee, mapExpr_triv hr fn, mapExprs_triv hr args]
  | .builtin b args n f => by simp only [mapNode, mapExprs_triv hr args]
  | .vaArg e => by simp only [mapNode, mapExpr_triv hr e]
  | .compoundLit n st => by simp only [mapNode, mapSteps_triv hr st]
  | .stmtExpr ls body v => by simp only [mapNode, mapStmts_triv hr body, mapOpt_triv hr v]
  | .atomicLoad e o f => by simp only [mapNode, mapExpr_triv hr e]
  | .atomicStore a b o f => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .atomicExchange a b o f => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .atomicRMW op a b f o => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b]
  | .atomicCompareExchange a b c w s f bu wb => by simp only [mapNode, mapExpr_triv hr a, mapExpr_triv hr b, mapExpr_triv hr c]
  | .atomicFence o => by simp only [mapNode]
  | .atomicSignalFence o => by simp only [mapNode]
  | .labelAddr f l => by simp only [mapNode]

theorem mapExprs_triv {r : RefMap} (hr : r.Triv) : ∀ es : Array Ast.Expr, mapExprs r es = es
  | ⟨es⟩ => by simp only [mapExprs, mapExprList_triv hr es]

theorem mapExprList_triv {r : RefMap} (hr : r.Triv) : ∀ es : List Ast.Expr, mapExprList r es = es
  | [] => by simp only [mapExprList]
  | e :: es => by simp only [mapExprList, mapExpr_triv hr e, mapExprList_triv hr es]

theorem mapOpt_triv {r : RefMap} (hr : r.Triv) : ∀ e : Option Ast.Expr, mapOpt r e = e
  | none => by simp only [mapOpt]
  | some e => by simp only [mapOpt, mapExpr_triv hr e]

theorem mapSteps_triv {r : RefMap} (hr : r.Triv) : ∀ st : Array InitStep, mapSteps r st = st
  | ⟨st⟩ => by simp only [mapSteps, mapStepList_triv hr st]

theorem mapStepList_triv {r : RefMap} (hr : r.Triv) : ∀ st : List InitStep, mapStepList r st = st
  | [] => by simp only [mapStepList]
  | .store p e :: st => by simp only [mapStepList, mapExpr_triv hr e, mapStepList_triv hr st]
  | .zero p :: st => by simp only [mapStepList, mapStepList_triv hr st]
  | .string p u n :: st => by simp only [mapStepList, mapStepList_triv hr st]

theorem mapStmt_triv {r : RefMap} (hr : r.Triv) : ∀ s : Stmt, mapStmt r s = s
  | .expr e => by simp only [mapStmt, mapExpr_triv hr e]
  | .init n st => by simp only [mapStmt, mapSteps_triv hr st]
  | .block ls body => by simp only [mapStmt, mapStmts_triv hr body]
  | .ite c t e => by simp only [mapStmt, mapExpr_triv hr c, mapStmt_triv hr t, mapStmt_triv hr e]
  | .while c b => by simp only [mapStmt, mapExpr_triv hr c, mapStmt_triv hr b]
  | .doWhile b c => by simp only [mapStmt, mapStmt_triv hr b, mapExpr_triv hr c]
  | .for c st b i => by simp only [mapStmt, mapOpt_triv hr c, mapOpt_triv hr st, mapStmt_triv hr b]
  | .switch e b => by simp only [mapStmt, mapExpr_triv hr e, mapStmt_triv hr b]
  | .case lo hi s => by simp only [mapStmt, mapStmt_triv hr s]
  | .default s => by simp only [mapStmt, mapStmt_triv hr s]
  | .label n s => by simp only [mapStmt, mapStmt_triv hr s]
  | .goto n => by simp only [mapStmt]
  | .break => by simp only [mapStmt]
  | .continue => by simp only [mapStmt]
  | .ret e => by simp only [mapStmt, mapOpt_triv hr e]
  | .null => by simp only [mapStmt]
  | .vlaBound b e => by simp only [mapStmt, mapExpr_triv hr e]
  | .vlaAlloc n e a => by simp only [mapStmt, mapExpr_triv hr e]
  | .vlaFree ns => by simp only [mapStmt]
  | .vlaExit ns j => by simp only [mapStmt, mapStmt_triv hr j]
  | .vmDecl n => by simp only [mapStmt]
  | .vmStatic s t => by simp only [mapStmt]
  | .asm i outs ins => by simp only [mapStmt, mapExprs_triv hr outs, mapExprs_triv hr ins]
  | .pragma p => by simp only [mapStmt]
  | .computedGoto e => by simp only [mapStmt, mapExpr_triv hr e]

theorem mapStmts_triv {r : RefMap} (hr : r.Triv) : ∀ ss : Array Stmt, mapStmts r ss = ss
  | ⟨ss⟩ => by simp only [mapStmts, mapStmtList_triv hr ss]

theorem mapStmtList_triv {r : RefMap} (hr : r.Triv) : ∀ ss : List Stmt, mapStmtList r ss = ss
  | [] => by simp only [mapStmtList]
  | s :: ss => by simp only [mapStmtList, mapStmt_triv hr s, mapStmtList_triv hr ss]
end

mutual
theorem mapStatic_triv {r : RefMap} (hr : r.Triv) : ∀ i : StaticInit, mapStatic r i = i
  | .scalar e => by simp only [mapStatic, mapExpr_triv hr e]
  | .array es => by simp only [mapStatic, mapStatics_triv hr es]
  | .struct es => by simp only [mapStatic, mapStatics_triv hr es]
  | .union i x => by simp only [mapStatic, mapStatic_triv hr x]
  | .string u => by simp only [mapStatic]
  | .zero => by simp only [mapStatic]

theorem mapStatics_triv {r : RefMap} (hr : r.Triv) : ∀ is : Array StaticInit, mapStatics r is = is
  | ⟨is⟩ => by simp only [mapStatics, mapStaticList_triv hr is]

theorem mapStaticList_triv {r : RefMap} (hr : r.Triv) : ∀ is : List StaticInit, mapStaticList r is = is
  | [] => by simp only [mapStaticList]
  | i :: is => by simp only [mapStaticList, mapStatic_triv hr i, mapStaticList_triv hr is]
end

theorem mapItem_triv {r : RefMap} (hr : r.Triv) (i : DataItem) : mapItem r i = i := by
  cases i <;> simp [mapItem, hr.null, hr.ren]

/-- A flattened initialiser with its zero runs merged (as the frontend
makes them, `DataItem.zeros`) is unchanged by a reference map that
rewrites nothing. -/
theorem mapInit_triv {r : RefMap} (hr : r.Triv) (i : GlobalInit)
    (hm : mergeZeros i.flat.toList = i.flat.toList) : mapInit r i = i := by
  have : i.flat.toList.map (mapItem r) = i.flat.toList := by
    conv => rhs; rw [← List.map_id i.flat.toList]
    exact List.map_congr_left fun x _ => mapItem_triv hr x
  simp only [mapInit, mapStatic_triv hr, this, hm]

/-! ### Resolution of units with visibility attributes only -/

theorem visOnly_aliasOf {a : SymbolAttrs} (h : a.visOnly = true) : a.aliasOf = none ∧ a.weak = false := by
  simp only [SymbolAttrs.visOnly, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩

/-- A unit without its primary entries' symbol attributes (`attrs` of
`globals` and `functions`). -/
def eraseAttrsUnit (P : Program) : Program :=
  { P with globals := ⟨P.globals.toList.map fun g => { g with attrs := {} }⟩,
           functions := ⟨P.functions.toList.map fun f => { f with attrs := {} }⟩ }

/-- The units without their primary entries' symbol attributes (those of
`globals` and `functions`; `ownAttrs`, `sharedGlobals` and
`sharedFunctions` are left as they are). -/
def Linked.eraseAttrs (L : Linked) : Linked := { L with units := L.units.map eraseAttrsUnit }

/-- Every attribute of the units' primary entries (the `attrs` of
`globals` and `functions`; `ownAttrs` and the shared-name entries are
not constrained) is a visibility, default or hidden
(`SymbolAttrs.visOnly`), with no inline-only definition, and every
flattened initialiser has its zero runs merged (as the frontend makes
them, `DataItem.zeros`). Not excluded: a common object
(`GlobalVar.common`), which resolution leaves common (it may erase its
visibility) and `ResolveOK.commonWeak` refuses weak (`Linked.objDefs`
keeps one of the common definitions of a name). -/
structure Linked.VisOnly (L : Linked) : Prop where
  objAttrs : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.attrs.visOnly = true
  funAttrs : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.attrs.visOnly = true
  noInline : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition ≠ .inlineOnly
  merged : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
    mergeZeros i.flat.toList = i.flat.toList

theorem def_beq_inline {d : FunctionDef} (h : (d == .inlineOnly) = true) : d = .inlineOnly := by
  revert h; cases d <;> decide

theorem filter_const_false' {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all [List.filter]

theorem filter_const_true' {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp_all [List.filter]

section
variable {LE : LinkEnv} {L : Linked} {ch : LinkChoice}

theorem aliasOf?_visOnly (h : L.VisOnly) (s : String) : L.aliasOf? LE s = none := by
  unfold Linked.aliasOf?
  rw [List.findSome?_eq_none_iff]
  rintro ⟨P, u⟩ hm
  have hP := List.fst_mem_of_mem_zipIdx hm
  have h1 : P.globals.toList.findSome? (fun g =>
      if (g.linkage == .external && g.symbol == s && !L.dropped LE u s g.linkage g.attrs) = true then g.attrs.aliasOf
      else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro g hg; split
    · exact (visOnly_aliasOf (h.objAttrs P hP g hg)).1
    · rfl
  have h2 : P.functions.toList.findSome? (fun f =>
      if (f.linkage == .external && f.symbol == s && !L.dropped LE u s f.linkage f.attrs) = true then f.attrs.aliasOf
      else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro f hf; split
    · exact (visOnly_aliasOf (h.funAttrs P hP f hf)).1
    · rfl
  simp only [h1, h2]; rfl

theorem inlineUsable_visOnly (h : L.VisOnly) {P : Program} (hP : P ∈ L.units) (f : String) :
    inlineUsable P f = false := by
  unfold inlineUsable
  rw [List.any_eq_false]
  intro g hg hc
  simp only [Bool.and_eq_true] at hc
  exact h.noInline P hP g hg (def_beq_inline hc.1.2)

theorem refMap_triv (h : L.VisOnly) (hn : ∀ s, L.nullSym LE s = false) {P : Program} (hP : P ∈ L.units)
    (u : Nat) : (L.refMap LE ch u P).Triv where
  ren s := by simp only [Linked.refMap, aliasOf?_visOnly h, Option.getD_none, ite_self]
  null s := by simp only [Linked.refMap, hn, Bool.and_false]
  callee p f := by simp only [Linked.refMap, inlineUsable_visOnly h hP, Bool.and_false, Bool.false_eq_true, ite_false]

theorem deadStaticIn_visOnly (h : L.VisOnly) {P : Program} (hP : P ∈ L.units) (live : List String)
    (g : GlobalVar) : deadStaticIn P live g = false := by
  unfold deadStaticIn
  rw [List.any_eq_false]
  intro f hf hc
  simp only [Bool.and_eq_true, bodyDeadIn] at hc
  exact h.noInline P hP f hf (def_beq_inline hc.1.1)

/-- **Resolution of units with visibility attributes only** is their
erasure, in every environment where `nullSym` is false of every name
(not only of the units' references: `LinkEnv.plain` is one), and for
every choice (there are no inline-only definitions to
choose for). For a plain link `Linked.resolveWith` returns the input;
whether that is a resolution (`Linked.Resolves`) is `ResolveOK`'s (an
environment overriding a strong definition admits none). One with a
visibility attribute on a symbol of the link is not plain. -/
theorem resolveWith_visOnly (h : L.VisOnly) (hn : ∀ s, L.nullSym LE s = false) (hp : L.plain = false) :
    L.resolveWith LE ch = L.eraseAttrs := by
  simp only [Linked.resolveWith, hp, Bool.false_eq_true, ite_false, Linked.eraseAttrs]
  congr 1
  have : ∀ x ∈ L.units.zipIdx, L.resolveUnit LE ch x.2 x.1 = eraseAttrsUnit x.1 := by
    rintro ⟨P, u⟩ hm
    have hP := List.fst_mem_of_mem_zipIdx hm
    have hr := refMap_triv (ch := ch) h hn hP u
    simp only [Linked.resolveUnit, eraseAttrsUnit, hr.ren, bne_self_eq_false, beq_self_eq_true,
      deadStaticIn_visOnly h hP, Bool.not_false, Bool.true_and, filter_const_false', filter_const_true', List.map_nil,
      List.append_nil]
    congr 2
    · apply List.map_congr_left
      intro g hg
      have ha := visOnly_aliasOf (h.objAttrs P hP g hg)
      simp only [Linked.resolveGlobal, hr.ren, Linked.dropped, ha.1, ha.2, Option.isSome_none,
        Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
      cases hi : g.init with
      | none => simp
      | some i => simp [mapInit_triv hr i (h.merged P hP g hg i hi)]
    · have hnil : List.filter (fun f => f.definition == .inlineOnly && !bodyDeadIn (liveFns P) f && !usesVaPack f)
          P.functions.toList = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hc
        simp only [Bool.and_eq_true] at hc
        exact h.noInline P hP f hf (def_beq_inline hc.1.1)
      rw [hnil, List.map_nil, List.append_nil]
      apply List.map_congr_left
      intro f hf
      have ha := visOnly_aliasOf (h.funAttrs P hP f hf)
      have hd : (f.definition == .inlineOnly) = false := by
        cases hd : (f.definition == .inlineOnly)
        · rfl
        · exact absurd (def_beq_inline hd) (h.noInline P hP f hf)
      simp only [Linked.resolveFun, Linked.resolvedName, hr.ren, Linked.dropped, ha.1, ha.2, Option.isSome_none, hd,
        bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
      cases hb : f.body with
      | none => simp
      | some b => simp [mapStmt_triv hr]
    · have : Linked.resolveShared (L.refMap LE ch u P) = id := funext fun f => by
        simp [Linked.resolveShared, hr.ren]
      rw [this, List.map_id]
  rw [List.map_congr_left this]
  show List.map (eraseAttrsUnit ∘ Prod.fst) _ = _
  rw [← List.map_map, List.zipIdx_map_fst]

/-- The resolutions of units with visibility attributes only, which are
not plain: their erasure, and nothing else. -/
theorem resolves_visOnly (h : L.VisOnly) (hn : ∀ s, L.nullSym LE s = false) (hp : L.plain = false)
    {L' : Linked} (hr : L.Resolves LE L') : L' = L.eraseAttrs := by
  obtain ⟨ch, -, rfl⟩ := hr
  exact resolveWith_visOnly h hn hp

/-- **Existence too**: the units' resolutions are their erasure, exactly
when some choice meets `ResolveOK` (any choice gives the erasure,
`resolveWith_visOnly`). -/
theorem resolves_visOnly_iff (h : L.VisOnly) (hn : ∀ s, L.nullSym LE s = false) (hp : L.plain = false)
    {L' : Linked} : L.Resolves LE L' ↔ L' = L.eraseAttrs ∧ ∃ ch, L.ResolveOK LE ch := by
  constructor
  · intro hr
    have he := resolves_visOnly h hn hp hr
    obtain ⟨ch, hok, _⟩ := hr
    exact ⟨he, ch, hok⟩
  · rintro ⟨rfl, ch, hok⟩
    exact ⟨ch, hok, (resolveWith_visOnly h hn hp).symm⟩

/-- The environment of the semantics without attributes leaves no weak
reference undefined. -/
theorem nullSym_plain (s : String) : L.nullSym LinkEnv.plain s = false := by
  simp [Linked.nullSym, LinkEnv.plain]

end

end VerifiedCC.C
