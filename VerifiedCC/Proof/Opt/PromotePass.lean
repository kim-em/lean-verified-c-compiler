/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteSim
import VerifiedCC.Proof.Opt.SsaSel
import VerifiedCC.Proof.Opt.Post

/-!
# Slot promotion meets the pass contract (M3-c-2b-ii-3)

docs/design/OPT.md, section 3.3 (M3). `promote_correct : promote.Correct`.

* **The link** (`promote_link`): a function the pass changes
  (`promEn`) is SSA construction of its raw rewrite (`promote_func`,
  `promF`). The raw program (the input with the chosen functions' raw
  rewrites, `RawRel`) refines the input for the input's marking
  (`Promote.refines`, its `hEn` from `Pass.Some`'s SSA premise and its
  `SymBelow` from `Start`); the output, SSA construction of the raw
  program's chosen functions (`Ssa.Mix`), refines the raw program for
  every marking (`Ssa.correct_mixOpt`); `Opt.Refines.trans_mo` composes
  them.
* **What the output keeps**: the raw rewrite replaces loads by `set`s,
  adds `set`s after writes (`rwInstP_refs`) and, with parameter
  candidates (M3-d-2, none while `parPm` is false), puts the prologue's
  loads of their slots first in the entry block (`refs_prologueAt`:
  slots the input references, `sel_par_ref`), so it keeps the
  slot discipline (`funcDisc_rwFuncWith`), call and return typing, and
  every reference but a replaced load's slot reference
  (`funcRefs_rwFuncWith_sub`, `_sup`); SSA construction keeps every
  reference (`funcRefs_func`). Hence `Pre` (`promote_pre`), the
  output's references among the input's (`promote_refs`: the pass adds
  none, and a slot whose only reference was a replaced load may lose
  it), the foreign references (`promote_imports`), the headers
  (`promote_header`) and `SsaInt` (`promote_keepsSsa`).
* **Regressions of the simulation**, their matching premises taken as
  hypotheses: a raw call to a function block tagged for unit 1, from
  any caller, enters the raw rewrite of unit 1's `f`
  (`Promote.call_two_units`, by inversion of the raw `CallStep`), and
  promotion's call matching (`call_back`) matches a raw call from unit 0
  whose callee resolves to unit 1's `f` by the source's call into unit
  1's `f`, not unit 0's (`Promote.call_back_two_units`); a
  return with no destination, internal or external, advances the
  caller's record to `k + 1` on its successful branch
  (`Promote.ret_none_internal`, `ret_none_external`), and the internal
  return's premises are met, with records running the rewrite
  (`ret_none_internal_witness`); a store followed by the supplied
  `set`, its operand having no value in the raw activation, has one raw
  step, to `.wrong`, and the source's store goes to `.wrong` too
  (`Promote.write_undef`), and one whose raw step reaches a running
  state is followed by exactly one silent raw step, the `set`
  (`Promote.write_ok`); the rewrite of a store of `divZero` (`1 / 0`,
  which `detE` certifies) to an `int` candidate's slot is the store and
  its `set`, and its raw step goes to `.wrong` with the source's
  (`Promote.write_divZero`); the simulation's index is 0 after a failing
  write (`write_undef_index`), 1 in the lookahead (`lookahead_entry`)
  and 0 again after the added `set`, with no source step
  (`lookahead_exit`).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

/-! ### References kept by SSA construction -/

section SsaRefs
open VerifiedCC.Compile.Ssa

theorem instRefs_rwInst (fn : SymRef) (N : Nat) (σ : Env) (n : Nat) (i : Inst) :
    instRefs fn (rwInst N σ n i) = instRefs fn i := by
  cases i with
  | callMem _ f =>
    cases f <;> simp only [rwInst, instRefs, renCallee, exprRefs_renE, List.flatMap_map, renA]
  | _ => simp only [rwInst, instRefs, instrRefs_renI, exprRefs_renE, List.flatMap_map]

theorem bodyRefs_rwBody (fn : SymRef) (N : Nat) :
    ∀ (σ : Env) (n : Nat) (is : List Inst), (rwBody N σ n is).flatMap (instRefs fn) = is.flatMap (instRefs fn)
  | _, _, [] => rfl
  | σ, n, i :: is => by
    simp only [rwBody, List.flatMap_cons, instRefs_rwInst, bodyRefs_rwBody fn N _ _ is]

theorem termRefs_rwTerm (fn : SymRef) (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (t : Term) :
    termRefs fn (rwTerm N phi σ t) = termRefs fn t := by
  cases t with
  | jump e => simp only [rwTerm, termRefs, edgeRefs_rwEdge]
  | branch c a b => simp only [rwTerm, termRefs, edgeRefs_rwEdge, exprRefs_renE]
  | ret v first => rcases v with _ | v <;> simp [rwTerm, termRefs, renA, exprRefs_renE]
  | trap => rfl

theorem funcRefs_pre (f : Func) : funcRefs (pre f) = funcRefs f := by
  unfold pre
  split
  · simp [funcRefs, addEntry, termRefs, edgeRefs]
  · rfl

/-- **SSA construction keeps a function's references.** -/
theorem funcRefs_func (f : Func) : funcRefs (func f) = funcRefs f := by
  unfold func body
  split
  · rw [← funcRefs_pre f]
    have hn : (pre f).name = f.name := by unfold pre; split <;> rfl
    simp only [funcRefs, rwBlocks, List.flatMap_map, rwBlock, bodyRefs_rwBody, termRefs_rwTerm, hn]
  · rfl

end SsaRefs

/-! ### The raw rewrite's instructions -/

section Raw
variable {C : Std.HashMap SlotId Cand} {D : Claims} {N : Nat} {st : St}

theorem exprRefs_roundExpr (fn : SymRef) : ∀ (t : Sty) (e : Expr t), exprRefs fn (roundExpr t e) = exprRefs fn e
  | .int _ _, _ => rfl
  | .ptr, _ => rfl
  | .flt _, _ => rfl

/-- **The references of what the raw rewrite makes of one
instruction**: the instruction itself; a `set` from a temporary, of an
instruction (a replaced load) whose references are all slot references;
or the instruction followed by a `set` of an expression whose references
the instruction has (a certified write). `Promote.rwInstP_cases` gives
the load and write constructors, but not the load's slot pointer. -/
theorem rwInstP_refs (C : Std.HashMap SlotId Cand) (D : Claims) (N : Nat) (st : St) (i : Inst) :
    rwInstP C D N st i = [i] ∨
    (∃ (o : IR.Instr) (t : Sty) (x y : Temp t), i = .op o ∧ rwInstP C D N st i = [.op (.set x (.temp y))] ∧
      ∀ fn k, k ∈ instRefs fn i → ∃ s, k = .slot fn s) ∨
    (∃ (o : IR.Instr) (t : Sty) (y : Temp t) (e : Expr t), i = .op o ∧ rwInstP C D N st i = [i, .op (.set y e)] ∧
      ∀ fn k, k ∈ exprRefs fn e → k ∈ instRefs fn i) := by
  unfold rwInstP
  split
  · split
    · split
      · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, fun fn k hk => by
          simp only [instRefs, instrRefs, exprRefs, List.mem_singleton] at hk; exact ⟨_, hk⟩⟩)
      · exact .inl rfl
    · exact .inl rfl
  all_goals first
    | exact .inl rfl
    | (unfold rwWrite
       split
       · split
         · refine .inr (.inr ⟨_, _, _, _, rfl, rfl, fun fn k hk => ?_⟩)
           rw [exprRefs_roundExpr] at hk
           simp only [instRefs, instrRefs, List.mem_append]; exact .inr hk
         · exact .inl rfl
       · exact .inl rfl)

theorem refs_rwInstP_sub {fn : SymRef} {i : Inst} {k : RefKey}
    (h : k ∈ (rwInstP C D N st i).flatMap (instRefs fn)) : k ∈ instRefs fn i := by
  rcases rwInstP_refs C D N st i with e | ⟨o, t, x, y, rfl, e, -⟩ | ⟨o, t, y, ex, rfl, e, he⟩
  · rw [e] at h; simpa using h
  · rw [e] at h; simp [instRefs, instrRefs, exprRefs] at h
  · rw [e] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact he fn k (by simpa [instRefs, instrRefs] using h)

theorem refs_rwInstP_sup {fn : SymRef} {i : Inst} {k : RefKey} (h : k ∈ instRefs fn i)
    (hk : ∀ s, k ≠ .slot fn s) : k ∈ (rwInstP C D N st i).flatMap (instRefs fn) := by
  rcases rwInstP_refs C D N st i with e | ⟨o, t, x, y, rfl, e, hs⟩ | ⟨o, t, y, ex, rfl, e, -⟩
  · rw [e]; simpa using h
  · obtain ⟨s, rfl⟩ := hs fn k h; exact (hk s rfl).elim
  · rw [e]; simp [h]

theorem refs_rwBodyP_sub {fn : SymRef} {k : RefKey} :
    ∀ {st : St} {is : List Inst}, k ∈ (rwBodyP C D N st is).flatMap (instRefs fn) → k ∈ is.flatMap (instRefs fn)
  | _, [], h => by simp [rwBodyP] at h
  | st, i :: is, h => by
    simp only [rwBodyP, List.flatMap_append, List.mem_append, List.flatMap_cons] at h ⊢
    rcases h with h | h
    · exact .inl (refs_rwInstP_sub h)
    · exact .inr (refs_rwBodyP_sub h)

theorem refs_rwBodyP_sup {fn : SymRef} {k : RefKey} (hk : ∀ s, k ≠ .slot fn s) :
    ∀ {st : St} {is : List Inst}, k ∈ is.flatMap (instRefs fn) → k ∈ (rwBodyP C D N st is).flatMap (instRefs fn)
  | _, [], h => by simp at h
  | st, i :: is, h => by
    simp only [rwBodyP, List.flatMap_append, List.mem_append, List.flatMap_cons] at h ⊢
    rcases h with h | h
    · exact .inl (refs_rwInstP_sup h hk)
    · exact .inr (refs_rwBodyP_sup hk h)

/-- An instruction of the raw rewrite is an input instruction or a
`set`. -/
theorem mem_rwBodyP_set {j : Inst} :
    ∀ {st : St} {is : List Inst}, j ∈ rwBodyP C D N st is → j ∈ is ∨ ∃ (t : Sty) (x : Temp t) (e : Expr t), j = .op (.set x e)
  | _, [], h => by simp [rwBodyP] at h
  | st, i :: is, h => by
    simp only [rwBodyP, List.mem_append] at h
    rcases h with h | h
    · rcases rwInstP_refs C D N st i with e | ⟨o, t, x, y, rfl, e, -⟩ | ⟨o, t, y, ex, rfl, e, -⟩ <;> rw [e] at h
      · exact .inl (by simp at h; simp [h])
      · simp at h; exact .inr ⟨_, _, _, h⟩
      · simp at h
        rcases h with h | h
        · exact .inl (by simp [h])
        · exact .inr ⟨_, _, _, h⟩
    · rcases mem_rwBodyP_set h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

theorem tailOk_cons (A : IR.Label → List SlotId) (Dl : List SlotId) (i : Inst) (is : List Inst) (t : Term) :
    tailOk A Dl (i :: is) t =
      ((match i with | .alloc ss => decide ss.Nodup && ss.all (· ∉ Dl) | _ => true) && tailOk A (slotsAfter Dl i) is t) := by
  cases i <;> simp [tailOk, slotsAfter]

theorem tailOk_rwBodyP (A : IR.Label → List SlotId) (t : Term) :
    ∀ (Dl : List SlotId) (st : St) (is : List Inst), tailOk A Dl (rwBodyP C D N st is) t = tailOk A Dl is t
  | _, _, [] => rfl
  | Dl, st, i :: is => by
    simp only [rwBodyP]
    rcases rwInstP_refs C D N st i with e | ⟨o, t', x, y, rfl, e, -⟩ | ⟨o, t', y, ex, rfl, e, -⟩ <;> rw [e]
    · rw [List.singleton_append, tailOk_cons, tailOk_cons, tailOk_rwBodyP A t]
    · rw [List.singleton_append]; simp only [tailOk]; exact tailOk_rwBodyP A t Dl _ is
    · simp only [List.cons_append, List.nil_append, tailOk]; exact tailOk_rwBodyP A t Dl _ is

end Raw

/-! ### The raw rewrite of a function -/

section RawFunc
variable {f : Func} {σ : Sel}

theorem tailOk_ops (A : IR.Label → List SlotId) (Dl : List SlotId) (t : Term) :
    ∀ (ps is : List Inst), (∀ j ∈ ps, ∃ o, j = .op o) → tailOk A Dl (ps ++ is) t = tailOk A Dl is t
  | [], _, _ => rfl
  | j :: ps, is, h => by
    obtain ⟨o, rfl⟩ := h j (List.mem_cons_self ..)
    simp only [List.cons_append, tailOk]
    exact tailOk_ops A Dl t ps is fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem tailOk_prologueAt (A : IR.Label → List SlotId) (Dl : List SlotId) (t : Term) (l : IR.Label) (is : List Inst) :
    tailOk A Dl (prologueAt f σ.cands l ++ is) t = tailOk A Dl is t :=
  tailOk_ops A Dl t _ is fun _ hj => mem_prologueAt hj

/-- The prologue's references: its slots are the parameter candidates'. -/
theorem refs_prologueAt {l : IR.Label} {k : RefKey} (h : k ∈ (prologueAt f σ.cands l).flatMap (instRefs f.name)) :
    ∃ c ∈ σ.cands, c.par = true ∧ k = .slot f.name c.slot := by
  obtain ⟨j, hj, hk⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, hp, x, a, rfl⟩ := mem_prologueAt_load hj
  exact ⟨c, hc, hp, by simpa [instRefs, instrRefs, exprRefs] using hk⟩

/-- Each of the rewrite's references is one of the input's, given that
each parameter candidate's slot is referenced (`parOk`'s check); the
rewrite may drop some (a replaced load's). -/
theorem funcRefs_rwFuncWith_sub {k : RefKey}
    (hσ : ∀ c ∈ σ.cands, c.par = true → RefKey.slot f.name c.slot ∈ funcRefs f)
    (h : k ∈ funcRefs (rwFuncWith f σ)) : k ∈ funcRefs f := by
  unfold funcRefs at h ⊢
  obtain ⟨lb', hlb', hk⟩ := List.mem_flatMap.mp h
  obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hlb'
  simp only [rwFuncWith, List.flatMap_append, List.mem_append] at hk
  rcases hk with (hk | hk) | hk
  · obtain ⟨c, hc, hp, rfl⟩ := refs_prologueAt hk
    exact hσ c hc hp
  · exact List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append.mpr (.inl (refs_rwBodyP_sub hk))⟩
  · exact List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append.mpr (.inr hk)⟩

theorem funcRefs_rwFuncWith_sup {k : RefKey} (hk : ∀ s, k ≠ .slot f.name s) (h : k ∈ funcRefs f) :
    k ∈ funcRefs (rwFuncWith f σ) := by
  unfold funcRefs at h ⊢
  obtain ⟨lb, hlb, h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨lb, hlb, rfl⟩, ?_⟩
  simp only [rwFuncWith, List.flatMap_append, List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl (.inr (refs_rwBodyP_sup hk h))
  · exact .inr h

theorem funcDisc_rwFuncWith (h : FuncDisc f) : FuncDisc (rwFuncWith f σ) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  simp only [funcOk, rwFuncWith, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map] at hA ⊢
  exact ⟨hA.1, fun lb hlb => by rw [tailOk_prologueAt, tailOk_rwBodyP]; exact hA.2 lb hlb⟩

theorem calls_rwFuncWith (h : ∀ l blk, (l, blk) ∈ f.blocks → ∀ i ∈ blk.body, Bridge.CallTyped i) :
    ∀ l blk, (l, blk) ∈ (rwFuncWith f σ).blocks → ∀ i ∈ blk.body, Bridge.CallTyped i := by
  intro l blk hm i hi
  obtain ⟨b, hb, rfl⟩ := mem_rwFuncWith_blocks hm
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨c, -, -, x, a, rfl⟩ := mem_prologueAt_load hi
    trivial
  rcases mem_rwBodyP_set hi with hi | ⟨_, _, _, rfl⟩
  · exact h l b hb i hi
  · trivial

theorem rets_rwFuncWith (h : ∀ l blk, (l, blk) ∈ f.blocks → Bridge.RetTyped f blk.term) :
    ∀ l blk, (l, blk) ∈ (rwFuncWith f σ).blocks → Bridge.RetTyped (rwFuncWith f σ) blk.term := by
  intro l blk hm
  obtain ⟨b, hb, rfl⟩ := mem_rwFuncWith_blocks hm
  exact h l b hb

end RawFunc

/-! ### The pass's functions and units -/

section PassFacts
open VerifiedCC.Proof.Ssa (swF swF_true swF_false Mix AllOk correct_mixOpt good allOk func_ok func_ssaInt)
open VerifiedCC.Proof.Opt.Promote (rawFn rawFn_name RawRel)

/-- Whether slot promotion changes `f` (`promote`'s two conditions). -/
def promEn (f : Func) : Bool :=
  decide (loadCount (rwFunc f) < loadCount f) && decide (loadCount (Compile.Ssa.func (rwFunc f)) < loadCount f)

/-- The pass's output on `f` when `b` (SSA construction of the raw
rewrite), `f` otherwise. -/
def promF (b : Bool) (f : Func) : Func := swF b (rawFn b f)

@[simp] theorem promF_false (f : Func) : promF false f = f := rfl
@[simp] theorem promF_true (f : Func) : promF true f = Compile.Ssa.func (rwFunc f) := rfl
@[simp] theorem promF_name (b : Bool) (f : Func) : (promF b f).name = f.name := by cases b <;> rfl

theorem promote_func (g : Cfg.Unit) (f : Func) : promote.func g f = promF (promEn f) f := by
  simp only [Pass.func, promote]
  split
  · next h1 =>
    split
    · next h2 => simp [Result.body, promEn, h1, h2]
    · next h2 => simp [Result.body, promEn, h1, h2]
  · next h1 => simp [Result.body, promEn, h1]

theorem promote_unit (g : Cfg.Unit) : promote.unit g = { g with funcs := g.funcs.map fun f => promF (promEn f) f } := by
  simp only [Pass.unit]
  congr 1
  exact List.map_congr_left fun f _ => promote_func g f

theorem promote_unit' (g : Cfg.Unit) (b : Bool) :
    (if b then promote.unit g else g) = { g with funcs := g.funcs.map fun f => promF (b && promEn f) f } := by
  cases b
  · simp only [Bool.false_and, promF_false, List.map_id']; rfl
  · simp only [ite_true, Bool.true_and, promote_unit]

/-- A property of the pass's output functions, from one of the input's
kept by SSA construction of the raw rewrite. -/
theorem promote_mem {g : Cfg.Unit} {P : Func → Prop}
    (hk : ∀ f ∈ g.funcs, P f → P (Compile.Ssa.func (rwFunc f))) (hf : ∀ f ∈ g.funcs, P f) :
    ∀ F ∈ (promote.unit g).funcs, P F := by
  intro F hF
  rw [promote_unit] at hF
  obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hF
  cases promEn f
  · exact hf f hf'
  · exact hk f hf' (hf f hf')

theorem promote_header (g : Cfg.Unit) (f : Func) : Header (promote.func g f) = Header f := by
  rw [promote_func]; cases promEn f <;> rfl

/-- **Slot promotion keeps `Pre`.** -/
theorem promote_pre (g : Cfg.Unit) (h : Pre g) : Pre (promote.unit g) :=
  ⟨promote_mem (fun _ _ h => func_ok (funcOk_rwFuncWith _ h)) h.ok,
    promote_mem (fun _ _ h => func_nodup (params_rwFuncWith h)) h.nodup,
    ⟨promote_mem (fun _ _ h => h) h.prog.slotPos,
      promote_mem (fun _ _ h => func_calls (calls_rwFuncWith h)) h.prog.calls,
      promote_mem (fun _ _ h => func_rets (rets_rwFuncWith h)) h.prog.rets⟩,
    promote_mem (fun f hf hd => funcDisc_func (funcOk_rwFuncWith _ (h.ok f hf)) (funcDisc_rwFuncWith hd)) h.slots⟩

theorem promote_keepsSsa (g : Cfg.Unit) (hp : Pre g) (h : Cfg.SsaInt g) : Cfg.SsaInt (promote.unit g) := by
  intro F hF
  rw [promote_unit] at hF
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
  cases promEn f
  · exact h f hf
  · exact func_ssaInt (funcOk_rwFuncWith _ (hp.ok f hf)) (params_rwFuncWith (hp.nodup f hf))

/-- A parameter candidate of the selection has its slot referenced. -/
theorem sel_par_ref {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) (hp : c.par = true) :
    RefKey.slot f.name c.slot ∈ funcRefs f := by
  have h := (selOk_cands (Priv.selection_cands hc)).2 c hc
  simp only [candOk, hp, ite_true, Bool.and_eq_true] at h
  exact (parOk_int h.1.1.2.2).2.2.2.2

theorem funcRefs_promF_sub {b : Bool} {f : Func} {k : RefKey} (h : k ∈ funcRefs (promF b f)) : k ∈ funcRefs f := by
  cases b
  · exact h
  · rw [promF_true, funcRefs_func] at h; exact funcRefs_rwFuncWith_sub (fun c hc hp => sel_par_ref hc hp) h

theorem funcRefs_promF_sup {b : Bool} {f : Func} {k : RefKey} (hk : ∀ fn s, k ≠ .slot fn s) (h : k ∈ funcRefs f) :
    k ∈ funcRefs (promF b f) := by
  cases b
  · exact h
  · rw [promF_true, funcRefs_func]; exact funcRefs_rwFuncWith_sup (hk _) h

theorem promote_refs (g : Cfg.Unit) (k : RefKey) (h : Refs (promote.unit g) k) : Refs g k := by
  rw [promote_unit] at h
  obtain ⟨_, hF, hk⟩ := h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
  exact ⟨f, hf, funcRefs_promF_sub hk⟩

theorem promote_refs_sup (g : Cfg.Unit) {k : RefKey} (hk : ∀ fn s, k ≠ .slot fn s) (h : Refs g k) :
    Refs (promote.unit g) k := by
  rw [promote_unit]
  obtain ⟨f, hf, hk'⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, funcRefs_promF_sup hk hk'⟩

theorem promote_defines (g : Cfg.Unit) (r : SymRef) : Defines (promote.unit g) r ↔ Defines g r := by
  rw [promote_unit]
  simp only [Defines, List.mem_map]
  constructor
  · rintro (⟨_, ⟨f, hf, rfl⟩, hn⟩ | hy)
    · exact .inl ⟨f, hf, by simpa using hn⟩
    · exact .inr hy
  · rintro (⟨f, hf, hn⟩ | hy)
    · exact .inl ⟨_, ⟨f, hf, rfl⟩, by simpa using hn⟩
    · exact .inr hy

theorem promote_imports (g : Cfg.Unit) (k : SymRef × ForeignKind) (h : Foreign g k) : Foreign (promote.unit g) k := by
  obtain ⟨r, _ | _⟩ := k <;> simp only [Foreign, promote_defines, Pass.unit_imports] at h ⊢ <;>
    refine ⟨?_, h.2⟩
  · rcases h.1 with ⟨sig, hr⟩ | hi
    · exact .inl ⟨sig, promote_refs_sup g (fun _ _ => nofun) hr⟩
    · exact .inr hi
  · rcases h.1 with hr | hi
    · exact .inl (promote_refs_sup g (fun _ _ => nofun) hr)
    · exact .inr hi

/-! ### The link: SSA construction after the raw rewrite -/

/-- `Pass.Some` with the units selected for application (`ap`; their
functions may all be unchanged), each of which is in SSA form of its
non-floating temporaries when the pass needs it. -/
theorem some_spec_ssa {P : Pass} {gs gs' : List Cfg.Unit} (h : P.Some gs gs') :
    ∃ ap : Nat → Bool, (∀ u, gs'[u]? = gs[u]?.map fun g => if ap u then P.unit g else g) ∧
      ∀ u g, gs[u]? = some g → ap u = true → P.needsSsa = true → Cfg.SsaInt g := by
  induction h with
  | nil => exact ⟨fun _ => false, fun u => by simp, fun _ _ _ h => nomatch h⟩
  | keep _ ih =>
    obtain ⟨ap, hap, hs⟩ := ih
    refine ⟨fun u => match u with | 0 => false | u + 1 => ap u, fun u => ?_, fun u g hg ha => ?_⟩
    · cases u with
      | zero => simp
      | succ u => simpa using hap u
    · cases u with
      | zero => nomatch ha
      | succ u => exact hs u g (by simpa using hg) ha
  | apply _ hn ih =>
    obtain ⟨ap, hap, hs⟩ := ih
    refine ⟨fun u => match u with | 0 => true | u + 1 => ap u, fun u => ?_, fun u g hg ha => ?_⟩
    · cases u with
      | zero => simp
      | succ u => simpa using hap u
    · cases u with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg; exact hn
      | succ u => exact hs u g (by simpa using hg) ha

/-- Units whose functions are mapped, each unit by its own map. -/
theorem keys_map {gs hs : List Cfg.Unit} {Φ : Nat → Func → Func}
    (h : ∀ u : Nat, hs[u]? = gs[u]?.map fun (g : Cfg.Unit) => { g with funcs := g.funcs.map (Φ u) }) :
    syms hs = syms gs ∧ hs.map (·.decls) = gs.map (·.decls) := by
  constructor
  · rw [syms_eq, syms_eq]
    congr 1
    apply List.ext_getElem?
    intro u
    simp only [List.getElem?_map, h u, Option.map_map]
    cases gs[u]? <;> rfl
  · apply List.ext_getElem?
    intro u
    simp only [List.getElem?_map, h u, Option.map_map]
    cases gs[u]? <;> rfl

theorem funcIn_map {gs hs : List Cfg.Unit} {Φ : Nat → Func → Func} (hn : ∀ u f, (Φ u f).name = f.name)
    (h : ∀ u : Nat, hs[u]? = gs[u]?.map fun (g : Cfg.Unit) => { g with funcs := g.funcs.map (Φ u) }) (u : Nat) (sym : String) :
    funcIn hs u sym = (funcIn gs u sym).map (Φ u) := by
  simp only [Cfg.funcIn, h u]
  cases gs[u]? with
  | none => rfl
  | some g => simp only [Option.map_some, List.find?_map, Function.comp_def, hn]

theorem funcIn_name {gs : List Cfg.Unit} {u : Nat} {sym : String} {f : Func} (h : funcIn gs u sym = some f) :
    f.name.name = sym := by
  unfold Cfg.funcIn at h
  split at h
  · simpa using List.find?_some h
  · cases h

theorem funcIn_mem {gs : List Cfg.Unit} {u : Nat} {sym : String} {f : Func} (h : funcIn gs u sym = some f) :
    ∃ g, gs[u]? = some g ∧ f ∈ g.funcs := by
  unfold Cfg.funcIn at h
  split at h
  · next g hg => exact ⟨g, hg, List.mem_of_find?_eq_some h⟩
  · cases h

/-- **Slot promotion's link**: the output refines the input with no
escape, through the raw program (`Promote.refines`, for the input's
marking) and SSA construction of its changed functions
(`Ssa.correct_mixOpt`, for every marking), composed by
`Opt.Refines.trans_mo`. -/
theorem promote_link {gs gs' : List Cfg.Unit} (E : C.EnvSpec) (m₀ : C.Mem) (hpre : ∀ g ∈ gs, Pre g)
    (hst : Start gs m₀) (hs : promote.Some gs gs') :
    Opt.Refines (ModelOnly gs) (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) := by
  obtain ⟨ap, hap, hss⟩ := some_spec_ssa hs
  have hap' : ∀ u, gs'[u]? = gs[u]?.map fun (g : Cfg.Unit) => { g with funcs := g.funcs.map fun f => promF (ap u && promEn f) f } := by
    intro u; rw [hap u]; congr 1; funext g; exact promote_unit' g (ap u)
  let gsR := gs.mapIdx fun u (g : Cfg.Unit) => { g with funcs := g.funcs.map fun f => rawFn (ap u && promEn f) f }
  have hR : ∀ u, gsR[u]? = gs[u]?.map fun (g : Cfg.Unit) => { g with funcs := g.funcs.map fun f => rawFn (ap u && promEn f) f } :=
    fun u => List.getElem?_mapIdx ..
  -- The raw program.
  have kR := keys_map hR
  have hRaw : RawRel (fun u f => ap u && promEn f) gs gsR :=
    ⟨kR.1, kR.2, funcIn_map (Φ := fun u f => rawFn (ap u && promEn f) f) (fun _ _ => rawFn_name ..) hR⟩
  have hSB : Priv.SymBelow gs m₀.next := by
    intro u r bb h
    rw [Bridge.resolve_eq_genvOf, ← genvOf_heads] at h
    exact (hst.sym _ _ h).2
  have hEn : ∀ u sym f, funcIn gs u sym = some f → (ap u && promEn f) = true → Cfg.SsaIntF f := by
    intro u sym f hf he
    obtain ⟨g, hg, hm⟩ := funcIn_mem hf
    exact hss u g hg (Bool.and_eq_true_iff.mp he).1 rfl f hm
  have h₂ := Promote.refines hRaw hst hSB hEn E (ModelOnly gs)
  -- SSA construction of the raw program's changed functions.
  let En' : Nat → Func → Bool := fun u fn => match funcIn gs u fn.name.name with
    | some f => ap u && promEn f
    | none => false
  have k' := keys_map hap'
  have hK : Mix En' gsR gs' := by
    refine ⟨k'.1.trans kR.1.symm, k'.2.trans kR.2.symm, fun u sym => ?_⟩
    rw [funcIn_map (Φ := fun u f => promF (ap u && promEn f) f) (fun _ _ => promF_name ..) hap', hRaw.funcIn]
    cases hf : funcIn gs u sym with
    | none => rfl
    | some f =>
      simp only [Option.map_some, Option.some.injEq]
      have he : En' u (rawFn (ap u && promEn f) f) = (ap u && promEn f) := by
        simp only [En', rawFn_name, funcIn_name hf, hf]
      rw [he]; rfl
  have hok : ∀ g ∈ gsR, Cfg.Ok g ∧ ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup := by
    intro g hg
    obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp hg
    rw [hR u, Option.map_eq_some_iff] at hu
    obtain ⟨g₀, hg₀, rfl⟩ := hu
    have hp := hpre g₀ (List.mem_of_getElem? hg₀)
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩ <;> obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF <;>
      cases ap u && promEn f
    · exact hp.ok f hf
    · exact funcOk_rwFuncWith _ (hp.ok f hf)
    · exact hp.nodup f hf
    · exact params_rwFuncWith (hp.nodup f hf)
  have h₁ := correct_mixOpt E hK good (allOk (fun g hg => (hok g hg).1) (fun g hg => (hok g hg).2)) m₀ (fun _ => True)
  exact Refines.trans_mo h₁ h₂

end PassFacts

/-! ### Regressions of the simulation (`Proof/Opt/PromoteSim.lean`) -/

namespace Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem
open VerifiedCC.Compile.Opt (selection Cand promT detE Claims rwFunc roundExpr)
open VerifiedCC.Proof.Opt (Determ)

/-- Regression: a call's callee is looked up in the unit its function
block names, not the caller's. Two units, the second's function `f₁`
named `f` and chosen, the first's `f₀` (of any name) not; a raw call to
a function block tagged `(some 1, "f")`, whatever the caller's unit,
enters the raw rewrite of `f₁` at its entry block, in an activation of
unit 1 (inversion of the raw `CallStep`). -/
theorem call_two_units {g₀ g₁ : Cfg.Unit} {f₀ f₁ : Func} (h₁ : f₁.name.name = "f") {gsR : List Cfg.Unit}
    (hG : RawRel (fun u _ => u == 1) [{ g₀ with funcs := [f₀] }, { g₁ with funcs := [f₁] }] gsR)
    {log : List Event} {aR : Cfg.Act} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {body : List Inst} {term : Term} {stk : List Cfg.Frame} {m : Mem} {l : Option Event} {sR : Cfg.State}
    (hfun : ∀ b blk u sym, m.blocks b = some blk → blk.kind = .function u sym → u = some 1 ∧ sym = "f")
    (h : CallStep instrSem gsR log aR dst f sig args body term stk m l sR) :
    l = none ∧ ∃ eb σ bva vs va m'', (rwFunc f₁).block (rwFunc f₁).entry = some eb ∧
      sR = .run eb.body eb.term { Cfg.Act.start 1 (rwFunc f₁) σ bva vs with va } (.internal dst body term aR :: stk) m'' := by
  cases h with
  | internal _ _ _ hb _ hkd hfn _ _ _ _ he =>
    obtain ⟨hu, rfl⟩ := hfun _ _ _ _ hb hkd
    cases hu
    rw [hG.funcIn] at hfn
    simp only [Cfg.funcIn, List.getElem?_cons_succ, List.getElem?_cons_zero, List.find?_cons, h₁, beq_self_eq_true,
      Option.map_some, Option.some.injEq] at hfn
    subst hfn
    exact ⟨rfl, _, _, _, _, _, _, he, rfl⟩
  | external _ _ _ hb _ hkd => exact absurd (hfun _ _ _ _ hb hkd).1 (by simp)
  | placeRefused _ _ _ hb _ hkd => exact absurd (hfun _ _ _ _ hb hkd).1 (by simp)

/-- Regression: promotion's call matching looks the callee up in the
unit its function block names, not the caller's. Two units each with a
function named `f` (`f₀`, `f₁`), only unit 1's chosen; a raw call from
an activation of unit 0 whose callee resolves to a block tagged
`(some 1, "f")` is matched (`call_back`) by the source's call into `f₁`,
at its entry block, in an activation of unit 1. (The scenario's premises
`_h₀` and `_ha`, unit 0's same-name function and caller, are unused:
the match does not depend on them.) -/
theorem call_back_two_units {g₀ g₁ : Cfg.Unit} {f₀ f₁ : Func} (_h₀ : f₀.name.name = "f") (h₁ : f₁.name.name = "f")
    {gsR : List Cfg.Unit}
    (hG : RawRel (fun u _ => u == 1) [{ g₀ with funcs := [f₀] }, { g₁ with funcs := [f₁] }] gsR)
    {log : List Event} {a aR : Cfg.Act} {t : Trk} {dst : Option ATemp} {f : Callee} {sig : Sig} {args : List AExpr}
    {rest : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem} {l : Option Event}
    {sR : Cfg.State} (hA : ActM t.rw a aR) (_ha : a.unit = 0)
    (hu : ∀ y ∈ instrUses (.call dst f sig args), aR.temps y = a.temps y) (hS : StkM tr stk stkR)
    (hFl : Flags (fun u _ => u == 1) (codesOf (.run (.op (.call dst f sig args) :: rest) term a stk m)) (t :: tr))
    (hres : ∀ p b blk u sym, calleeVal instrSem (a.ctx [{ g₀ with funcs := [f₀] }, { g₁ with funcs := [f₁] }]) a.temps f =
      some (.ptr p) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.kind = .function u sym →
      u = some 1 ∧ sym = "f")
    (h : CallStep instrSem gsR log aR dst f sig args (rawBody t.rw a.fn t.pt.1 (t.pt.2 + 1) rest) term stkR m l sR) :
    l = none ∧ ∃ s', CallStep instrSem [{ g₀ with funcs := [f₀] }, { g₁ with funcs := [f₁] }] log a dst f sig args
        rest term stk m none s' ∧
      Post (fun u _ => u == 1) [{ g₀ with funcs := [f₀] }, { g₁ with funcs := [f₁] }]
        (.run (.op (.call dst f sig args) :: rest) term a stk m) (t :: tr) s' sR ∧
      ∃ eb σ bva vs va m'', f₁.block f₁.entry = some eb ∧
        s' = .run eb.body eb.term { Cfg.Act.start 1 f₁ σ bva vs with va } (.internal dst rest term a :: stk) m'' := by
  obtain ⟨s', hs, hP⟩ := call_back hG hA hu hS hFl h
  have hs' := hs
  cases hs with
  | internal hp _ hn hb _ hkd hfn _ _ _ _ he =>
    obtain ⟨hu', rfl⟩ := hres _ _ _ _ _ hp hn hb hkd
    cases hu'
    simp only [Cfg.funcIn, List.getElem?_cons_succ, List.getElem?_cons_zero, List.find?_cons, h₁, beq_self_eq_true,
      Option.some.injEq] at hfn
    subst hfn
    exact ⟨rfl, _, hs', hP, _, _, _, _, _, _, he, rfl⟩
  | external hp _ hn hb _ hkd => exact absurd (hres _ _ _ _ _ hp hn hb hkd).1 (by simp)
  | placeRefused hp _ hn hb _ hkd => exact absurd (hres _ _ _ _ _ hp hn hb hkd).1 (by simp)

section
variable {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR)
include hG

/-- Regression: a return with no destination into a caller of the units
resumes the caller after its call: the caller's record advances to the
next position (`k + 1`), where the raw code is the rewrite of the code
after the call. -/
theorem ret_none_internal {E : EnvSpec} {log : List Event} {a aR a₀ aR₀ : Cfg.Act} {t t₁ : Trk} {tr : List Trk}
    {r : Option AExpr} {first : List SlotId} {body : List Inst} {term' : Term} {stk stkR : List Cfg.Frame} {m : Mem}
    {l : Option Event} {sR' : Cfg.State}
    (hA : ActM t.rw a aR) (hu : ∀ y ∈ (Term.ret r first).uses, aR.temps y = a.temps y) (hA₀ : ActM t₁.rw a₀ aR₀)
    (hS : StkM tr stk stkR)
    (hFl : Flags En (codesOf (.run [] (.ret r first) a (.internal none body term' a₀ :: stk) m)) (t :: t₁ :: tr))
    (h : Cfg.Step instrSem gsR E log
      (.run [] (.ret r first) aR (.internal none (rawBody t₁.rw a₀.fn t₁.pt.1 (t₁.pt.2 + 1) body) term' aR₀ :: stkR) m)
      l sR') :
    ∃ s', Cfg.Step instrSem gs E log (.run [] (.ret r first) a (.internal none body term' a₀ :: stk) m) l s' ∧
      (s' = .wrong ∨ (∃ v m', s' = .run body term' (a₀.setDst none v) stk m') ∧
        ∃ ts', ts'.map (·.pt) = (t₁.pt.1, t₁.pt.2 + 1) :: tr.map (·.pt) ∧ CodesM (codesOf s') ts' (codesOf sR')) := by
  obtain ⟨s', hs, ts', hp, -, -, hC⟩ := term_back hG hA hu (.cons (.internal hA₀ rfl) hS) hFl h
  refine ⟨s', hs, ?_⟩
  cases hs with
  | retInternal => exact .inr ⟨⟨_, _, rfl⟩, ts', by rw [hp]; rfl, hC⟩
  | retIndetUB => exact .inl rfl
  | retOut hn => exact (hn _ _ _ _ _ rfl).elim
  | retOutRefused hn => exact (hn _ _ _ _ _ rfl).elim
  | retOutUB hn => exact (hn _ _ _ _ _ rfl).elim
  | retUB => exact .inl rfl

omit hG in
/-- **Non-vacuity of `ret_none_internal`**: its premises hold, with both
activations running the raw rewrite (`rw = true`), the raw activations
the source's with their functions' raw rewrites, and the raw program's
return (of no value) into a caller with no destination; so its
conclusion is reached, the caller's record at `(l, k + 1)`. -/
theorem ret_none_internal_witness (E : EnvSpec) (log : List Event) (a a₀ : Cfg.Act) (l k : Nat)
    (body : List Inst) (term' : Term) (m : Mem) :
    ∃ s', Cfg.Step instrSem [] E log (.run [] (.ret none []) a (.internal none body term' a₀ :: []) m) none s' ∧
      (s' = .wrong ∨ (∃ v m', s' = .run body term' (a₀.setDst none v) [] m') ∧
        ∃ ts', ts'.map (·.pt) = [(l, k + 1)] ∧
          CodesM (codesOf s') ts'
            (codesOf (.run (rawBody true a₀.fn l (k + 1) body) term' ({ a₀ with fn := rawFn true a₀.fn }.setDst none .void) []
              (m.freeAll ({ a with fn := rawFn true a.fn }.retAll []))))) := by
  have hG : RawRel (fun _ _ => true) [] [] := ⟨rfl, rfl, fun u sym => by simp [Cfg.funcIn]⟩
  have hA : ActM true a { a with fn := rawFn true a.fn } := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have hA₀ : ActM true a₀ { a₀ with fn := rawFn true a₀.fn } := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have hFl : Flags (fun _ _ => true) (codesOf (.run [] (.ret none []) a (.internal none body term' a₀ :: []) m))
      [⟨(0, 0), true, Temps.init⟩, ⟨(l, k), true, Temps.init⟩] := .cons rfl (.cons rfl .nil)
  exact ret_none_internal (t := ⟨(0, 0), true, Temps.init⟩) (t₁ := ⟨(l, k), true, Temps.init⟩) hG hA
    (fun _ h => by simp [Term.uses] at h) hA₀ .nil hFl (.retInternal rfl (by simp [Val.Indet]))

/-- Regression: an external call's return with no destination resumes
the caller after its call: the caller's record advances to the next
position (`k + 1`), where the raw code is the rewrite of the code after
the call. -/
theorem ret_none_external {E : EnvSpec} {log : List Event} {a₀ aR₀ : Cfg.Act} {t₁ : Trk} {tr : List Trk}
    {f : String} {args : List AbiVal} {hist : List Event} {rt : Option AbiTy} {body : List Inst} {term' : Term}
    {stk stkR : List Cfg.Frame} {m : Mem} {r : Option AbiVal} {ops : List EnvOp} {sR' : Cfg.State}
    (hA₀ : ActM t₁.rw a₀ aR₀) (hS : StkM tr stk stkR)
    (hFl : Flags En (codesOf (.wait (.pending f args hist rt none body term' a₀ :: stk) m)) (t₁ :: tr))
    (h : Cfg.Step instrSem gsR E log
      (.wait (.pending f args hist rt none (rawBody t₁.rw a₀.fn t₁.pt.1 (t₁.pt.2 + 1) body) term' aR₀ :: stkR) m)
      (some (.extRet r ops)) sR') :
    ∃ s', Cfg.Step instrSem gs E log (.wait (.pending f args hist rt none body term' a₀ :: stk) m) (some (.extRet r ops)) s' ∧
      (s' = .envWrong ∨ (∃ v m', s' = .run body term' (a₀.setDst none v) stk m') ∧
        ∃ ts', ts'.map (·.pt) = (t₁.pt.1, t₁.pt.2 + 1) :: tr.map (·.pt) ∧ CodesM (codesOf s') ts' (codesOf sR')) := by
  obtain ⟨s', hs, ts', hp, -, -, hC⟩ := wait_back hG (.cons (.pending hA₀ rfl) hS) hFl h
  refine ⟨s', hs, ?_⟩
  cases hs with
  | extRet => exact .inr ⟨⟨_, _, rfl⟩, ts', by rw [hp]; simp [Ssa.adv], hC⟩
  | envBad => exact .inl rfl

/-- Regression: a store of a candidate's type followed by the supplied
`set` (the shape of a certified write's rewrite; the premises do not
tie the slot to the candidate's or the sequence to the rewrite), its
operand having no value in the raw activation, has exactly one raw step,
silent, to `.wrong`, and the source's store goes to `.wrong` too
(`write_back`'s terminal arm): the raw program takes no added `set`.
`divZero` is such an operand, which `detE` certifies. -/
theorem write_undef {E : EnvSpec} {log : List Event} {a aR : Cfg.Act} (hA : ActM true a aR) {c : Cand}
    (hc : c ∈ (selection a.fn).cands) {s : SlotId} {e : Expr c.ty} {al : Nat} (hnf : c.ty.isFlt = false)
    (hdet : ∀ v, e.eval (a.ctx gs) a.temps = some v → Determ v)
    (hvar : ∀ y ∈ (Inst.op (.store (.slot s) e al)).uses, y ∈ a.fn.vars)
    (he : e.eval (aR.ctx gsR) aR.temps = none)
    {rest restR : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    {l : Option Event} {sR₁ : Cfg.State} (hS : StkM tr stk stkR)
    (h : Cfg.Step instrSem gsR E log
      (.run (.op (.store (.slot s) e al) :: .op (.set (promT (Compile.Ssa.modulus a.fn) c c.ty) (roundExpr c.ty e)) :: restR)
        term aR stkR m) l sR₁) :
    l = none ∧ sR₁ = .wrong ∧ Cfg.Step instrSem gs E log (.run (.op (.store (.slot s) e al) :: rest) term a stk m) none .wrong := by
  have hw : l = none ∧ sR₁ = .wrong := by
    cases h with
    | op _ _ hx => cases hx with | store _ hv => rw [he] at hv; cases hv
    | opUB => exact ⟨rfl, rfl⟩
    | vaArgPlacedUB hva => cases hva
    | vol hv => cases hv
    | atomVol hv => cases hv
    | volUB hv => cases hv
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨s', hs, hP⟩ := write_back hG hA hc (.inl rfl) hnf hdet hvar (rest := rest) hS h log
  rcases hP with ⟨-, rfl⟩ | ⟨-, hR, -⟩
  · exact ⟨rfl, rfl, hs⟩
  · exact hR.elim

/-- Regression: a store followed by the supplied `set` (as in
`write_undef`) whose raw step reaches a running state (it succeeded) is
followed by exactly one raw step, the `set`, silent, to a state matching
the source's after the store (`write_back`'s lookahead arm, which
`Promote.sim` takes as `R1`). -/
theorem write_ok {E : EnvSpec} {log : List Event} {a aR : Cfg.Act} (hA : ActM true a aR) {c : Cand}
    (hc : c ∈ (selection a.fn).cands) {s : SlotId} {e : Expr c.ty} {al : Nat} (hnf : c.ty.isFlt = false)
    (hdet : ∀ v, e.eval (a.ctx gs) a.temps = some v → Determ v)
    (hvar : ∀ y ∈ (Inst.op (.store (.slot s) e al)).uses, y ∈ a.fn.vars)
    {rest restR : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame} {m : Mem}
    {l : Option Event} {sR₁ : Cfg.State} (hS : StkM tr stk stkR)
    (h : Cfg.Step instrSem gsR E log
      (.run (.op (.store (.slot s) e al) :: .op (.set (promT (Compile.Ssa.modulus a.fn) c c.ty) (roundExpr c.ty e)) :: restR)
        term aR stkR m) l sR₁) (hR : IsRun sR₁) (log' : List Event) :
    ∃ s', Cfg.Step instrSem gs E log (.run (.op (.store (.slot s) e al) :: rest) term a stk m) l s' ∧ l = none ∧
      ∃ sR₂, Cfg.Step instrSem gsR E log' sR₁ none sR₂ ∧
        (∀ l₂ sR₂', Cfg.Step instrSem gsR E log' sR₁ l₂ sR₂' → l₂ = none ∧ sR₂' = sR₂) ∧
        InstPost true tr a stk rest restR term s' sR₂ := by
  obtain ⟨s', hs, hP⟩ := write_back hG hA hc (.inl rfl) hnf hdet hvar (rest := rest) hS h log'
  rcases hP with ⟨hF, he⟩ | ⟨hl, -, hR₂⟩
  · subst he; cases sR₁ <;> simp_all [IsRun, Fin]
  · exact ⟨s', hs, hl, hR₂⟩

end

/-- `1 / 0` at `int`: certified by `detE` (no temporary), and with no
value (C17 6.5.5p5). -/
def divZero : Expr .cint := .bin .div (.const 1) (.const 0)

theorem divZero_detE (D : Claims) : detE D divZero = true := rfl

theorem divZero_eval (X : Cfg.Ctx) (ρ : Cfg.Temps) : divZero.eval X ρ = none := rfl

/-- Regression: the rewrite of a store of `divZero` to a candidate's slot
at `int` is the store followed by the candidate's `set` (`detE`
certifying the operand), and the raw program's step from it goes to
`.wrong`, as the source's store does (`write_undef` at `divZero`, on
the rewrite's own instructions). -/
theorem write_divZero {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR) {E : EnvSpec} {log : List Event} {a aR : Cfg.Act} (hA : ActM true a aR) {slot idx : Nat}
    {decl : SlotDecl} (hc : (⟨slot, idx, .cint, decl, false⟩ : Cand) ∈ (selection a.fn).cands) {s : SlotId}
    (hC : (Compile.Opt.candTab (selection a.fn).cands)[s]? = some ⟨slot, idx, .cint, decl, false⟩) {al : Nat}
    (st : Compile.Opt.St) {rest restR : List Inst} {term : Term} {tr : List Trk} {stk stkR : List Cfg.Frame}
    {m : Mem} {l : Option Event} {sR₁ : Cfg.State} (hS : StkM tr stk stkR)
    (h : Cfg.Step instrSem gsR E log
      (.run (Compile.Opt.rwInstP (Compile.Opt.candTab (selection a.fn).cands) (selection a.fn).claims
        (Compile.Ssa.modulus a.fn) st (.op (.store (.slot s) divZero al)) ++ restR) term aR stkR m) l sR₁) :
    Compile.Opt.rwInstP (Compile.Opt.candTab (selection a.fn).cands) (selection a.fn).claims (Compile.Ssa.modulus a.fn) st
        (.op (.store (.slot s) divZero al)) =
      [.op (.store (.slot s) divZero al),
        .op (.set (promT (Compile.Ssa.modulus a.fn) ⟨slot, idx, .cint, decl, false⟩ .cint) (roundExpr .cint divZero))] ∧
      l = none ∧ sR₁ = .wrong ∧
      Cfg.Step instrSem gs E log (.run (.op (.store (.slot s) divZero al) :: rest) term a stk m) none .wrong := by
  have hrw : Compile.Opt.rwInstP (Compile.Opt.candTab (selection a.fn).cands) (selection a.fn).claims
      (Compile.Ssa.modulus a.fn) st (.op (.store (.slot s) divZero al)) =
      [.op (.store (.slot s) divZero al),
        .op (.set (promT (Compile.Ssa.modulus a.fn) ⟨slot, idx, .cint, decl, false⟩ .cint) (roundExpr .cint divZero))] := by
    simp only [Compile.Opt.rwInstP, Compile.Opt.rwWrite, hC]
    simp [divZero_detE]
  rw [hrw] at h
  refine ⟨hrw, write_undef hG (c := ⟨slot, idx, .cint, decl, false⟩) (e := divZero) hA hc rfl
    (fun v hv => by rw [divZero_eval] at hv; cases hv) (fun y hy => by simp [Inst.uses, instrUses, divZero, exprVars] at hy)
    (divZero_eval _ _) hS h⟩

/-! The simulation's index around a certified write (`Promote.sim.step`):
0 at a matched pair, 1 in the lookahead after a successful write's raw
step, 0 again after the added `set` with no source step; 0 after a
failing one. -/

/-- Regression: a failing certified write (`rawN = 2`, `BackOut`'s
terminal arm, `write_undef`) leaves the simulation at index 0, both
executions at `.wrong`. -/
theorem write_undef_index {En : Nat → Func → Bool} {gs gsR : List Cfg.Unit} (hG : RawRel En gs gsR) {n₀ : Nat}
    (hSB : Priv.SymBelow gs n₀) (hEn : ∀ u sym f, Cfg.funcIn gs u sym = some f → En u f = true → SsaIntF f)
    (E : EnvSpec) {log : List Event} {s sR : Cfg.State} {ts : List Trk}
    (hR0 : R0 En n₀ sR s) (hn : rawN s ts = 2) (hM : Match En s ts sR) (hI : Inv En n₀ s ts)
    (hR : Cfg.Step instrSem gsR E log sR none .wrong) (hs : Cfg.Step instrSem gs E log s none .wrong) :
    SimR gsR E En n₀ 0 (.wrong, log) (.wrong, log) := by
  obtain ⟨-, -, -, hc, hL⟩ := hR0
  exact ⟨rfl, r0_after hG hSB hEn E hM hI hc hL hs (by rw [hn]; exact rawSteps_two_fin hR trivial) (post_fin trivial)⟩

/-- Regression: after a successful certified write's raw step (as
`write_ok` gives), the pair is in the lookahead, at index 1. -/
theorem lookahead_entry {gsR : List Cfg.Unit} {E : EnvSpec} {En : Nat → Func → Bool} {n₀ : Nat} {tl : List Event}
    {sR₁ sR₂ s' : Cfg.State} (hR : IsRun sR₁) (h1 : Cfg.Step instrSem gsR E tl sR₁ none sR₂)
    (h2 : ∀ l₂ sR₂', Cfg.Step instrSem gsR E tl sR₁ l₂ sR₂' → l₂ = none ∧ sR₂' = sR₂) (h0 : R0 En n₀ sR₂ s') :
    SimR gsR E En n₀ 1 (sR₁, tl) (s', tl) :=
  ⟨rfl, hR, sR₂, h1, h2, h0⟩

/-- Regression: from the lookahead (any index above 0), the raw state's
one step is silent and returns the pair to index 0 with the source's
state unchanged (no source step). -/
theorem lookahead_exit {gsR : List Cfg.Unit} {E : EnvSpec} {En : Nat → Func → Bool} {n₀ i : Nat}
    {t s t' : Cfg.State} {tl sl : List Event} {l : Option Event}
    (h : SimR gsR E En n₀ (i + 1) (t, tl) (s, sl)) (ht : Cfg.Step instrSem gsR E tl t l t') :
    l = none ∧ SimR gsR E En n₀ 0 (t', tl) (s, sl) := by
  obtain ⟨he, -, sR₂, -, h2, hR0⟩ := h
  obtain ⟨rfl, rfl⟩ := h2 _ _ ht
  exact ⟨rfl, he, hR0⟩

end Promote

/-- **Slot promotion meets the pass contract.** -/
theorem promote_correct : promote.Correct where
  header := promote_header
  pre := promote_pre
  refs := promote_refs
  imports := promote_imports
  keepsSsa := promote_keepsSsa
  correct _ _ E m₀ hpre hst hs := promote_link E m₀ hpre hst hs

end VerifiedCC.Proof.Opt
