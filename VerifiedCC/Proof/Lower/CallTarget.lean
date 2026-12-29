/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallFacts
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.SliceRefs

/-!
# The definition a direct call reaches

A direct call of `g` in unit `a.unit` evaluates its callee to the block
of `g`'s symbol (`AtomR.sym`), and that block, a function block, is the
block of the definition of that symbol, if any (`FunBlocks`). So the
definition C enters is the one the unit's own declaration of `g` names,
when that declaration is a definition (`callTarget`'s first part).
Otherwise the declaration is prototyped, and so is the call, or both
are without a prototype and the call passes no argument
(`Slice.checkFunction`, `Slice.unprotoDeclOk`, `Slice.unprotoCallOk`),
and the definition C enters, in another unit, may have a prototype or
not (an external old-style definition).
For a definition of the unit without a prototype, the call's type is
checked against the type it is entered at (`Slice.CallDefOK`'s second branch, from
`Slice.unprotoCallOk`); `CallDefOK`'s first branch gives only the two
prototype flags. For a definition with a prototype, in this unit or
another, the call's compatibility with it comes from C itself
(`C.CallStep.internal`'s check, `Linked.CompatTy`, C17 6.5.2.2p9; used
by `SimCall.call_reach` and `lc_of_c`), not from `CallDefOK`, and so
does the agreement of a prototyped call with another unit's old-style
definition (`C.ArgsOK`, 6.5.2.2p9 and 6.7.6.3p15, against its
parameters' passed types; `SimCall.lc_of_c`). A call
reaching the environment is through a prototype or passes no argument
through a type without one and with no parameter list: `callTarget`
gives that an environment block means the declaration has no body, and
`SimCall.call_reach` combines that with `CallDefOK` to get
`fty.prototyped = true ∨ (fty.prototyped = false ∧ fty.params = [] ∧
args = #[])`.
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend
open SF SliceCheck

/-! ### The units' symbols -/

/-- The symbols of a unit that lowers, its objects' and its functions',
unused declarations included, are distinct (`Names`). -/
theorem lowerAt_allSyms {am : Bool} {fl vo : Bool} {k : List String} {p : Ast.Program} {U : Lc.Unit} (h : lowerKAt ⟨fl, vo, false, am, false⟩ k p = .ok U) :
    (Names.allSyms p).Nodup := by
  have hs := (lowerAt_ok h).1
  unfold sourceRejectionsAt at hs
  have hn := (isEmpty_append.1 hs).2
  unfold Names.check at hn
  have h2 := (isEmpty_append.1 hn).2
  split at h2
  · assumption
  · cases h2

theorem funs_nodup {p : Ast.Program} (h : (Names.allSyms p).Nodup) : (p.functions.toList.map (·.symbol)).Nodup :=
  (List.nodup_append.1 h).2.1

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l →
    f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with h1 | ha' <;> rcases List.mem_cons.1 hb with h2 | hb'
    · rw [h1, h2]
    · subst h1; exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · subst h2; exact absurd (he.symm ▸ List.mem_map_of_mem ha') h.1
    · exact inj_of_nodup_map h.2 ha' hb' he

/-- A function of the unit with the symbol `s` is the first one
(`find?`). -/
theorem fun_unique {p : Ast.Program} (h : (Names.allSyms p).Nodup) {f d : FunctionDecl} {s : String}
    (hf : f ∈ p.functions.toList) (hs : f.symbol = s) (hd : p.functions.toList.find? (·.symbol == s) = some d) :
    f = d := by
  have hdm := List.mem_of_find?_eq_some hd
  have hds : d.symbol = s := by have := _root_.List.find?_some hd; simpa using this
  exact inj_of_nodup_map (funs_nodup h) hf hdm (hs.trans hds.symm)

/-- The linkage of the first function of the symbol `s` is the symbol's
(no object has it). -/
theorem declLinkage_of_find {p : Ast.Program} (h : (Names.allSyms p).Nodup) {s : String} {d : FunctionDecl}
    (hd : p.functions.toList.find? (·.symbol == s) = some d) : C.declLinkage p s = some d.linkage := by
  unfold C.declLinkage
  have hdm := List.mem_of_find?_eq_some hd
  have hds : d.symbol = s := by have := _root_.List.find?_some hd; simpa using this
  cases hfg : p.globals.toList.find? (·.symbol == s) with
  | none => simp [hd]
  | some g =>
    exfalso
    have hgm := List.mem_of_find?_eq_some hfg
    have hgs : g.symbol = s := by have := _root_.List.find?_some hfg; simpa using this
    unfold Names.allSyms at h
    exact (List.nodup_append.1 h).2.2 _ (List.mem_map.2 ⟨g, hgm, hgs⟩) _ (List.mem_map.2 ⟨d, hdm, hds⟩) rfl

theorem units_nodup {am mem : Bool} {fl vo : Bool} {ps : List Ast.Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ R ps us) {u : Nat}
    {P : Ast.Program} (hP : ps[u]? = some P) : (Names.allSyms P).Nodup := by
  obtain ⟨U, hU⟩ := lowerAt_unit hl hP
  exact lowerAt_allSyms hU

/-! ### Definitions of a symbol -/

theorem mem_funDefs {L : C.Linked} {u : Nat} {P : Ast.Program} (hP : L.units[u]? = some P) {d : FunctionDecl}
    {b : FunctionBody} (hd : d ∈ P.functions.toList) (hb : d.body = some b) :
    (u, d, b) ∈ L.funDefs (C.symOf u d.symbol d.linkage) := by
  unfold C.Linked.funDefs C.Linked.funDecls
  refine List.mem_filterMap.2 ⟨(u, d), List.mem_flatMap.2 ⟨(u, P), ?_, ?_⟩, by simp [hb]⟩
  · unfold C.Linked.unitsOf C.symOf
    by_cases hx : d.linkage = .external
    · simp only [hx, ite_true]
      exact List.mem_map.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, rfl⟩
    · simp [hx, hP]
  · exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩

theorem of_mem_funDefs {L : C.Linked} {s : C.Sym} {u : Nat} {f : FunctionDecl} {b : FunctionBody}
    (h : (u, f, b) ∈ L.funDefs s) :
    ∃ P, L.units[u]? = some P ∧ f ∈ P.functions.toList ∧ C.symOf u f.symbol f.linkage = s ∧ f.body = some b := by
  unfold C.Linked.funDefs C.Linked.funDecls at h
  obtain ⟨⟨u', f'⟩, hm, he⟩ := List.mem_filterMap.1 h
  obtain ⟨⟨u'', P⟩, hu, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨g, hg, hge⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at hge
  obtain ⟨rfl, rfl⟩ := hge
  obtain ⟨hgm, hgs⟩ := List.mem_filter.1 hg
  obtain ⟨b', hb', hbe⟩ := Option.map_eq_some_iff.1 he
  simp only [Prod.mk.injEq] at hbe
  obtain ⟨rfl, rfl, rfl⟩ := hbe
  refine ⟨P, ?_, hgm, of_decide_eq_true hgs, hb'⟩
  unfold C.Linked.unitsOf at hu
  split at hu
  · split at hu
    · simp only [List.mem_singleton, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      assumption
    · cases hu
  · obtain ⟨⟨P', v⟩, hv, he⟩ := List.mem_map.1 hu
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact List.mk_mem_zipIdx_iff_getElem?.1 hv

/-! ### The block a direct call reaches -/

section
variable {fl vo : Bool} {ps : List Ast.Program} [Profiles ps] {us : List Lc.Unit}

/-- The block a direct call of `g` resolves to, declared first as `d₀` in
the caller's unit, is the one of `g`'s symbol. -/
theorem resolve_sym {am : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) {a : C.Act} {P : Ast.Program} (hP : ps[a.unit]? = some P)
    {g : String} {d₀ : FunctionDecl} (hd₀ : P.functions.toList.find? (·.symbol == g) = some d₀)
    {b : Nat} (hr : (srcL ps).resolve a.unit g = some b) :
    (srcL ps).syms[b]? = some (C.symOf a.unit g d₀.linkage) := by
  have hnd := units_nodup hl hP
  have hlk := declLinkage_of_find hnd hd₀
  have hres : (srcL ps).blockOf (C.symOf a.unit g d₀.linkage) = some b := by
    unfold C.Linked.resolve at hr
    have hP' : (srcL ps).units[a.unit]? = some P := hP
    simp only [hP', hlk] at hr
    exact hr
  unfold C.Linked.blockOf at hres
  split at hres
  · rename_i hs
    cases hres
    have hl := List.idxOf_lt_length_of_mem hs
    rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
  · cases hres

/-- **What C enters at a direct call of `g`, declared first as `d₀` in
the caller's unit `P`, through the block of `g`'s symbol** (`FunBlocks`):
a definition `(d, body)` of unit `u` is `d₀` itself if `d₀` is a
definition; and the environment's block is reached only if `d₀` is no
definition. -/
theorem callTarget {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) {a : C.Act} {P : Ast.Program} (hP : ps[a.unit]? = some P)
    {g : String} {d₀ : FunctionDecl} (hd₀ : P.functions.toList.find? (·.symbol == g) = some d₀)
    {b : Nat} (hr : (srcL ps).resolve a.unit g = some b) {m : C.Mem} (hfb : FunBlocks (srcL ps) m) {blk : C.Block}
    (hb : m.blocks b = some blk) :
    (∀ u sym d body, blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
      ∀ b₀, d₀.body = some b₀ → u = a.unit ∧ d = d₀ ∧ body = b₀) ∧
    (∀ sym, blk.kind = .function none sym → d₀.body = none) := by
  have hnd := units_nodup hl hP
  have hdm := List.mem_of_find?_eq_some hd₀
  have hds : d₀.symbol = g := by have := _root_.List.find?_some hd₀; simpa using this
  have hsyms := resolve_sym hl hP hd₀ hr
  have hmem : ∀ b₀, d₀.body = some b₀ → (a.unit, d₀, b₀) ∈ (srcL ps).funDefs (C.symOf a.unit g d₀.linkage) :=
    fun b₀ hb₀ => hds ▸ mem_funDefs hP hdm hb₀
  refine ⟨fun u sym d body hk hdef => ?_, fun sym hk => ?_⟩
  · obtain ⟨s, hs, rfl, hfo⟩ := hfb b blk hb _ _ hk
    rw [hsyms] at hs; cases hs
    rcases hfo with ⟨u', f', body', hfd, hu⟩ | ⟨-, hu⟩
    rotate_left
    · cases hu
    cases hu
    -- `(d, body)` is the first function of its symbol in unit `u`.
    obtain ⟨Q, hQ⟩ := Progress.funDefIn_unit hdef
    obtain ⟨hdQ, hbQ⟩ := Progress.funDefIn_mem hQ hdef
    have hfind : Q.functions.toList.find? (·.symbol == (C.symOf a.unit g d₀.linkage).name) = some d := by
      have hdef' := hdef
      simp only [C.Linked.funDefIn, hQ] at hdef'
      split at hdef'
      · rename_i f hf
        obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 hdef'
        cases he; exact hf
      · cases hdef'
    have hname : (C.symOf a.unit g d₀.linkage).name = g := by unfold C.symOf; split <;> rfl
    rw [hname] at hfind
    -- The definition of the symbol is `f'` of unit `u`, which is `d`.
    obtain ⟨Q', hQ', hfm, hfs, hfb'⟩ := of_mem_funDefs (show (u, f', body') ∈ _ by rw [hfd]; simp)
    rw [hQ] at hQ'; cases hQ'
    have hfsym : f'.symbol = g := by
      have h1 := congrArg C.Sym.name hfs
      rw [hname] at h1
      have h2 : (C.symOf u f'.symbol f'.linkage).name = f'.symbol := by unfold C.symOf; split <;> rfl
      rw [h2] at h1; exact h1
    have hfd' : f' = d := fun_unique (units_nodup hl hQ) hfm hfsym hfind
    subst hfd'
    -- Where `d₀` is a definition, it is the symbol's one, so `d` is `d₀`.
    intro b₀ hb₀
    have hm := hmem b₀ hb₀
    rw [hfd, List.mem_singleton] at hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    rw [hbQ] at hfb'; cases hfb'
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨s, hs, rfl, hfo⟩ := hfb b blk hb _ _ hk
    rw [hsyms] at hs; cases hs
    rcases hfo with ⟨u', f', body', -, hu⟩ | ⟨hfd, -⟩
    · cases hu
    cases hb₀ : d₀.body with
    | none => rfl
    | some b₀ =>
      have hm := hmem b₀ hb₀
      rw [hfd] at hm; cases hm

/-- **A direct call of `g` reaching the environment's block**: `g`'s
symbol, declared first as `d₀` in the caller's unit, has no definition
in the linked program (`FunBlocks`, `FunOK`). -/
theorem callTarget_env {am : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) {a : C.Act} {P : Ast.Program}
    (hP : ps[a.unit]? = some P) {g : String} {d₀ : FunctionDecl} (hd₀ : P.functions.toList.find? (·.symbol == g) = some d₀)
    {b : Nat} (hr : (srcL ps).resolve a.unit g = some b) {m : C.Mem} (hfb : FunBlocks (srcL ps) m) {blk : C.Block}
    (hb : m.blocks b = some blk) {sym : String} (hk : blk.kind = .function none sym) :
    (srcL ps).funDefs (C.symOf a.unit g d₀.linkage) = [] := by
  obtain ⟨s, hs, -, hfo⟩ := hfb b blk hb _ _ hk
  rw [resolve_sym hl hP hd₀ hr] at hs; cases hs
  rcases hfo with ⟨_, _, _, _, hu⟩ | ⟨hfd, -⟩
  · cases hu
  · exact hfd

end

/-- A call C makes is checked against its callee's declaration in the
unit (`Typed.calleeCompat`, `Slice.unprotoCallOk`), at any `mem`: a call
of a scalar result (`hnc`) is of no memory statement's call
(`memCallOk_comp`), as in `call_typed`. -/
theorem call_callee {am : Bool} {vo : Bool} {fl : Bool} {ps : List Ast.Program} [Profiles ps] {e₁ : C.RExpr} {c k a stk m fn cargs fty gen ty kids x e'}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e₁ c k a stk m)) (hp : C.Plug e₁ (.op (.call fn cargs fty gen) ty kids) x e')
    (hnc : ∀ k, fty.ret.ty ≠ .composite k) :
    ∃ P, ps[a.unit]? = some P ∧ Typed.calleeCompat (actY P a) fty fn = true ∧
      Slice.unprotoCallOk P.functions fn fty cargs = true := by
  have htr : ∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ (.op (.call fn cargs fty gen) ty kids) := by
    cases mem with
    | false =>
      rcases hinv.typed.1 with ⟨P, hP, htr, -⟩ | ⟨_, _, _, _, ⟨_, _, hse, _⟩ | hse⟩
      · exact ⟨P, hP, (plug_TR hp htr).1⟩
      · exact absurd rfl (sePre_pos hse hp).not_call
      · exact absurd rfl (sePost_pos hse hp).not_call
    | true =>
      rcases hinv.typed.1 with ⟨P, hP, htr, -⟩ | ⟨_, _, _, _, ⟨_, _, hse, _⟩ | hse⟩ | ⟨_, P, hP, _, hmr⟩
      · exact ⟨P, hP, (plug_TR hp htr).1⟩
      · exact absurd rfl (sePre_pos hse hp).not_call
      · exact absurd rfl (sePost_pos hse hp).not_call
      · rcases memR_plug hp hmr with ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨P, hP, h⟩
        · cases h with
          | tr h _ => exact ⟨P, hP, h⟩
          | callOp hok => obtain ⟨k, hk⟩ := memCallOk_comp hok; exact (hnc k hk).elim
  obtain ⟨P, hP, htr⟩ := htr
  obtain ⟨⟨c', l', hs⟩, -⟩ := tr_op htr
  refine ⟨P, hP, ?_⟩
  cases fl with
  | false =>
    rcases hs with h | h | h | h
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
      exact h.2
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h
  | true =>
    rcases hs with h | h | h | h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ite_false, Typed.node', Bool.and_eq_true] at h
      exact h.2
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h

/-- The declaration a checked direct call names, and what the call's type
satisfies against it (`Slice.CallDefOK`). -/
theorem callee_decl {Y : Typed.Ctx} {fty : FunType} {fn : Ast.Expr} {f : String} {args : Array Ast.Expr}
    (h : Typed.calleeCompat Y fty fn = true ∧ Slice.unprotoCallOk Y.P.functions fn fty args = true)
    (hd : directOf fn = some f) :
    ∃ d, Y.P.functions.toList.find? (·.symbol == f) = some d ∧ Slice.CallDefOK d fty args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := directOf_some hd
  obtain ⟨h, hu⟩ := h
  simp only [Typed.calleeCompat] at h
  split at h
  · exact ⟨_, ‹_›, Slice.callDefOK_of hu ‹_›⟩
  · cases h

end VerifiedCC.Proof.Lower
