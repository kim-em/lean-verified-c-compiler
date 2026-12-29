/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.ExprMap
import VerifiedCC.IR.Cfg.Ssa

/-!
# Rewriting expressions keeps SSA of the non-floating temporaries

docs/design/OPT.md, section 2.3 (M2). A rewrite of a function's
expressions (`mapFunc k`) keeps its labels, block parameters,
instruction destinations and edge targets, so its definition sites,
paths, reachability and dominance are the input's; when the rewriter
reads no temporary its input did not (`VarsSub k`), every use is one of
the input's, so `Cfg.SsaIntF` is kept (`ssaIntF_map`).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

/-- The rewriter reads no temporary its input did not. -/
def VarsSub (k : (t : Sty) → Expr t → Expr t) : Prop := ∀ t (e : Expr t) y, y ∈ exprVars (k t e) → y ∈ exprVars e

section
variable {k : (t : Sty) → Expr t → Expr t}

theorem mapInst_defs (i : Inst) : (mapInst k i).defs = i.defs := by
  cases i with
  | op i => cases i <;> rfl
  | _ => rfl

theorem argVars_map (hk : VarsSub k) {args : List AExpr} {y : ATemp}
    (h : y ∈ (mapArgs k args).flatMap fun a => exprVars a.2) : y ∈ args.flatMap fun a => exprVars a.2 := by
  simp only [mapArgs, List.flatMap_map, List.mem_flatMap] at h ⊢
  obtain ⟨a, ha, hy⟩ := h
  exact ⟨a, ha, hk _ _ _ hy⟩

theorem mapInst_uses (hk : VarsSub k) {i : Inst} {y : ATemp} (h : y ∈ (mapInst k i).uses) : y ∈ i.uses := by
  cases i with
  | op i =>
    cases i <;> simp only [mapInst, mapInstr, Inst.uses, instrUses, List.mem_append] at h ⊢
    all_goals first
      | exact hk _ _ _ h
      | (obtain h | h := h
         · exact .inl (hk _ _ _ h)
         · exact .inr (hk _ _ _ h))
      | (obtain (h | h) | h := h
         · exact .inl (.inl (hk _ _ _ h))
         · exact .inl (.inr (hk _ _ _ h))
         · exact .inr (hk _ _ _ h))
      | exact h
      | skip
    case call dst f sig args =>
      rcases h with h | h
      · left; cases f <;> simp only [mapCallee, calleeVars] at h ⊢
        · exact h
        · exact hk _ _ _ h
      · exact .inr (argVars_map hk h)
  | alloc | free => simp [mapInst, Inst.uses] at h
  | dynAlloc s n dims =>
    simp only [mapInst, Inst.uses, List.mem_append, List.mem_flatMap, List.mem_map] at h ⊢
    rcases h with h | ⟨_, ⟨e, he, rfl⟩, h⟩
    · exact .inl (hk _ _ _ h)
    · exact .inr ⟨e, he, hk _ _ _ h⟩
  | alloca x n => exact hk _ _ _ h
  | callMem dst f sig n al args => exact h
  | endFull => exact h

theorem mapEdge_uses (hk : VarsSub k) {e : Edge} {y : ATemp} (h : y ∈ (mapEdge k e).uses) : y ∈ e.uses :=
  argVars_map hk h

theorem mapTerm_uses (hk : VarsSub k) {t : Term} {y : ATemp} (h : y ∈ (mapTerm k t).uses) : y ∈ t.uses := by
  cases t with
  | jump e => exact mapEdge_uses hk h
  | branch c t f =>
    simp only [mapTerm, Term.uses, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (hk _ _ _ h))
    · exact .inl (.inr (mapEdge_uses hk h))
    · exact .inr (mapEdge_uses hk h)
  | ret v first =>
    cases v with
    | none => simp [mapTerm, Term.uses] at h
    | some a => exact hk _ _ _ h
  | trap => simp [mapTerm, Term.uses] at h

theorem succ_map {f : Func} {l l' : Label} : Succ (mapFunc k f) l l' ↔ Succ f l l' := by
  simp only [Succ, block_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, e, he, rfl⟩
    simp only [mapBlock, mapTerm_edges, List.mem_map] at he
    obtain ⟨e, he, rfl⟩ := he
    exact ⟨b, hb, e, he, rfl⟩
  · rintro ⟨b, hb, e, he, rfl⟩
    exact ⟨mapBlock k b, ⟨b, hb, rfl⟩, mapEdge k e, by simp only [mapBlock, mapTerm_edges]; exact List.mem_map_of_mem he, rfl⟩

theorem path_map {f : Func} {l₀ l : Label} {ls : List Label} : Path (mapFunc k f) l₀ ls l ↔ Path f l₀ ls l := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | step _ hs ih => exact .step ih (by first | exact succ_map.mp hs | exact succ_map.mpr hs)

theorem reachable_map {f : Func} {l : Label} : Reachable (mapFunc k f) l ↔ Reachable f l := by
  simp only [Reachable, mapFunc_entry, path_map]

theorem dominates_map {f : Func} {d l : Label} : Dominates (mapFunc k f) d l ↔ Dominates f d l := by
  simp only [Dominates, mapFunc_entry, path_map]

theorem defAt_map {f : Func} {x : ATemp} {l : Label} {pos : Option Nat} :
    DefAt (mapFunc k f) x l pos ↔ DefAt f x l pos := by
  cases pos with
  | none =>
    simp only [DefAt, block_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩; exact ⟨b, hb, hx⟩
    · rintro ⟨b, hb, hx⟩; exact ⟨_, ⟨b, hb, rfl⟩, hx⟩
  | some i =>
    simp only [DefAt, block_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, _, hi, hx⟩
      simp only [mapBlock, List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨ins, hi, rfl⟩ := hi
      exact ⟨b, hb, ins, hi, by rwa [mapInst_defs] at hx⟩
    · rintro ⟨b, hb, ins, hi, hx⟩
      exact ⟨_, ⟨b, hb, rfl⟩, mapInst k ins, by simp [mapBlock, hi], by rwa [mapInst_defs]⟩

theorem useAt_map (hk : VarsSub k) {f : Func} {x : ATemp} {l : Label} {i : Nat}
    (h : UseAt (mapFunc k f) x l i) : UseAt f x l i := by
  obtain ⟨_, hb, hu⟩ := h
  rw [block_map, Option.map_eq_some_iff] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  refine ⟨b, hb, ?_⟩
  rcases hu with ⟨_, hi, hx⟩ | ⟨hi, hx⟩
  · simp only [mapBlock, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨ins, hi, rfl⟩ := hi
    exact .inl ⟨ins, hi, mapInst_uses hk hx⟩
  · simp only [mapBlock, List.length_map] at hi hx
    exact .inr ⟨hi, mapTerm_uses hk hx⟩

/-- **A rewrite that reads no new temporary keeps `Cfg.SsaIntF`** of a
function. -/
theorem ssaIntF_map (hk : VarsSub k) {f : Func} (h : SsaIntF f) : SsaIntF (mapFunc k f) where
  ok := funcOk_map k h.ok
  params l b hb := by
    rw [block_map, Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact h.params l b hb
  oneDef x l pos l' pos' hx h₁ h₂ := h.oneDef x l pos l' pos' hx (defAt_map.mp h₁) (defAt_map.mp h₂)
  dom x l i l' pos hx hr hu hd := by
    rcases h.dom x l i l' pos hx (reachable_map.mp hr) (useAt_map hk hu) (defAt_map.mp hd) with h | ⟨hne, hdom⟩
    · exact .inl h
    · exact .inr ⟨hne, dominates_map.mpr hdom⟩

end

end VerifiedCC.Proof.Opt
