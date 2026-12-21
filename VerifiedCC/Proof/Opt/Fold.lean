/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Compile.Opt.Refs
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Proof.Opt.ExprMap
import VerifiedCC.Proof.Opt.MapSsa

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt VerifiedCC.C

theorem eval_of_lit {t : Sty} {e : Expr t} {x : Int} (h : lit e = some x) (X : Cfg.Ctx) (ρ : Temps) :
    e.eval X ρ = some (.int x) := by
  cases e <;> simp [lit] at h
  subst h; rfl

theorem eval_mkConst {X : Cfg.Ctx} {ρ : Temps} {w : Bits} {s : Bool} {r : Int} {d : Expr (.int w s)}
    (h : d.eval X ρ = some (.int r)) : (mkConst w s r d).eval X ρ = d.eval X ρ := by
  unfold mkConst; split <;> simp_all [Expr.eval]

/-- **Folding keeps every expression's value**, in every context. -/
theorem eval_foldE (X : Cfg.Ctx) (ρ : Temps) : ∀ {t : Sty} (e : Expr t), (foldE t e).eval X ρ = e.eval X ρ := by
  intro t e
  induction e with
  | bin op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := eval_of_lit hx X ρ; have hb := eval_of_lit hy X ρ
      split
      · next r hr =>
        rw [eval_mkConst (by simp only [Expr.eval, ha, hb, asInt, hr, Option.map_some])]
        simp only [Expr.eval, iha, ihb]
      · simp only [Expr.eval, iha, ihb]
    · simp only [Expr.eval, iha, ihb]
  | shift op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := eval_of_lit hx X ρ; have hb := eval_of_lit hy X ρ
      split
      · next r hr =>
        rw [eval_mkConst (by simp only [Expr.eval, ha, hb, asInt, hr, Option.map_some])]
        simp only [Expr.eval, iha, ihb]
      · simp only [Expr.eval, iha, ihb]
    · simp only [Expr.eval, iha, ihb]
  | un op a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := eval_of_lit hx X ρ
      split
      · next r hr =>
        rw [eval_mkConst (by simp only [Expr.eval, ha, asInt, hr, Option.map_some])]
        simp only [Expr.eval, iha]
      · simp only [Expr.eval, iha]
    · simp only [Expr.eval, iha]
  | cmp op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := eval_of_lit hx X ρ; have hb := eval_of_lit hy X ρ
      rw [eval_mkConst (by simp only [Expr.eval, ha, hb, asInt])]
      simp only [Expr.eval, iha, ihb]
    · simp only [Expr.eval, iha, ihb]
  | lnot a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := eval_of_lit hx X ρ
      rw [eval_mkConst (by simp only [Expr.eval, ha, asInt])]
      simp only [Expr.eval, iha]
    · simp only [Expr.eval, iha]
  | conv a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := eval_of_lit hx X ρ
      rw [eval_mkConst (by simp only [Expr.eval, ha, asInt])]
      simp only [Expr.eval, iha]
    · simp only [Expr.eval, iha]
  | fneg a iha => simp [foldE, Expr.eval, iha]
  | fcmp op a b iha ihb => simp [foldE, Expr.eval, iha, ihb]
  | ftruth a iha => simp [foldE, Expr.eval, iha]
  | itof a iha => simp [foldE, Expr.eval, iha]
  | ftoi a iha => simp [foldE, Expr.eval, iha]
  | _ => rfl

/-! ## What folding keeps of an expression -/

theorem lit_eq_some {w : Bits} {s : Bool} {e : Expr (.int w s)} {x : Int} (h : lit e = some x) :
    ∃ v, e = .const v := by
  cases e <;> simp [lit] at h
  exact ⟨_, rfl⟩

theorem mkConst_cases (w : Bits) (s : Bool) (r : Int) (d : Expr (.int w s)) :
    mkConst w s r d = .const (BitVec.ofInt w.n r) ∨ mkConst w s r d = d := by
  unfold mkConst; split
  · exact .inl rfl
  · exact .inr rfl

/-- Folding keeps an expression's references: a folded operator's operands
are constants. -/
theorem exprRefs_foldE (fn : SymRef) : ∀ {t : Sty} (e : Expr t), exprRefs fn (foldE t e) = exprRefs fn e := by
  intro t e
  have hc : ∀ {w s} {a : Expr (.int w s)} {x}, lit (foldE _ a) = some x → exprRefs fn (foldE _ a) = [] := by
    intro w s a x h; obtain ⟨v, hv⟩ := lit_eq_some h; rw [hv]; rfl
  induction e with
  | bin op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := hc hx; have hb := hc hy
      split
      · rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprRefs]
      · simp only [exprRefs, iha, ihb]
    · simp only [exprRefs, iha, ihb]
  | shift op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := hc hx; have hb := hc hy
      split
      · rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprRefs]
      · simp only [exprRefs, iha, ihb]
    · simp only [exprRefs, iha, ihb]
  | un op a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := hc hx
      split
      · rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprRefs]
      · simp only [exprRefs, iha]
    · simp only [exprRefs, iha]
  | cmp op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := hc hx; have hb := hc hy
      rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprRefs]
    · simp only [exprRefs, iha, ihb]
  | lnot a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := hc hx
      rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprRefs]
    · simp only [exprRefs, iha]
  | conv a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := hc hx
      rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprRefs]
    · simp only [exprRefs, iha]
  | fneg a iha => simp [foldE, exprRefs, iha]
  | fcmp op a b iha ihb => simp [foldE, exprRefs, iha, ihb]
  | ftruth a iha => simp [foldE, exprRefs, iha]
  | itof a iha => simp [foldE, exprRefs, iha]
  | ftoi a iha => simp [foldE, exprRefs, iha]
  | _ => rfl

/-! ## The identity rewrite -/

theorem mapArgs_id (args : List AExpr) : mapArgs (fun _ e => e) args = args := by
  simp [mapArgs]

theorem mapInstr_id (i : Instr) : mapInstr (fun _ e => e) i = i := by
  cases i with
  | call dst f sig args => cases f <;> simp [mapInstr, mapCallee, mapArgs_id]
  | _ => rfl

theorem mapFunc_id (f : Func) : mapFunc (fun _ e => e) f = f := by
  have hi : ∀ i : Inst, mapInst (fun _ e => e) i = i := by
    intro i; cases i <;> simp [mapInst, mapInstr_id]
  have ht : ∀ t : Term, mapTerm (fun _ e => e) t = t := by
    intro t; rcases t with ⟨l, args⟩ | ⟨c, ⟨l₁, a₁⟩, ⟨l₂, a₂⟩⟩ | v | _ <;>
      simp [mapTerm, mapEdge, mapArgs_id]
  have hb : ∀ b : Cfg.Block, mapBlock (fun _ e => e) b = b := by
    intro b
    have : (mapInst fun _ e => e) = id := funext hi
    simp [mapBlock, this, ht]
  simp [mapFunc, hb]

/-! ## The pass on a function and on a unit -/

/-- The rewriter `fold` applies to function `f`: folding where it makes
the function smaller, the identity otherwise. -/
def foldRw (f : Func) : (t : Sty) → Expr t → Expr t :=
  if funcSize (foldFunc f) < funcSize f then foldE else fun _ e => e

theorem fold_func (g : Cfg.Unit) (f : Func) : fold.func g f = mapFunc (foldRw f) f := by
  simp only [Pass.func, fold, foldRw]
  split
  · rfl
  · simp [Result.body, mapFunc_id]

theorem fold_unit (g : Cfg.Unit) : fold.unit g = { g with funcs := g.funcs.map fun f => mapFunc (foldRw f) f } := by
  simp only [Pass.unit]
  congr 1
  exact List.map_congr_left fun f _ => fold_func g f

theorem eval_foldRw (f : Func) (X : Cfg.Ctx) (ρ : Temps) (t : Sty) (e : Expr t) :
    (foldRw f t e).eval X ρ = e.eval X ρ := by
  unfold foldRw; split
  · exact eval_foldE X ρ e
  · rfl

theorem exprRefs_foldRw (f : Func) (fn : SymRef) (t : Sty) (e : Expr t) : exprRefs fn (foldRw f t e) = exprRefs fn e := by
  unfold foldRw; split
  · exact exprRefs_foldE fn e
  · rfl

/-- Folding reads no temporary its input did not. -/
theorem exprVars_foldE : ∀ {t : Sty} (e : Expr t) {y : ATemp}, y ∈ exprVars (foldE t e) → y ∈ exprVars e := by
  intro t e
  induction e with
  | bin op a b iha ihb =>
    intro y h
    have hd : y ∈ exprVars (Expr.bin op (foldE _ a) (foldE _ b)) → y ∈ exprVars (Expr.bin op a b) := by
      simp only [exprVars, List.mem_append]; exact Or.imp iha ihb
    simp only [foldE] at h
    split at h
    · split at h
      · rcases mkConst_cases .. with h' | h' <;> rw [h'] at h
        · simp [exprVars] at h
        · exact hd h
      · exact hd h
    · exact hd h
  | shift op a b iha ihb =>
    intro y h
    have hd : y ∈ exprVars (Expr.shift op (foldE _ a) (foldE _ b)) → y ∈ exprVars (Expr.shift op a b) := by
      simp only [exprVars, List.mem_append]; exact Or.imp iha ihb
    simp only [foldE] at h
    split at h
    · split at h
      · rcases mkConst_cases .. with h' | h' <;> rw [h'] at h
        · simp [exprVars] at h
        · exact hd h
      · exact hd h
    · exact hd h
  | un op a iha =>
    intro y h
    have hd : y ∈ exprVars (Expr.un op (foldE _ a)) → y ∈ exprVars (Expr.un op a) := by
      simp only [exprVars]; exact iha
    simp only [foldE] at h
    split at h
    · split at h
      · rcases mkConst_cases .. with h' | h' <;> rw [h'] at h
        · simp [exprVars] at h
        · exact hd h
      · exact hd h
    · exact hd h
  | cmp op a b iha ihb =>
    intro y h
    have hd : y ∈ exprVars (Expr.cmp op (foldE _ a) (foldE _ b)) → y ∈ exprVars (Expr.cmp op a b) := by
      simp only [exprVars, List.mem_append]; exact Or.imp iha ihb
    simp only [foldE] at h
    split at h
    · rcases mkConst_cases .. with h' | h' <;> rw [h'] at h
      · simp [exprVars] at h
      · exact hd h
    · exact hd h
  | lnot a iha =>
    intro y h
    have hd : y ∈ exprVars (Expr.lnot (foldE _ a)) → y ∈ exprVars (Expr.lnot a) := by
      simp only [exprVars]; exact iha
    simp only [foldE] at h
    split at h
    · rcases mkConst_cases .. with h' | h' <;> rw [h'] at h
      · simp [exprVars] at h
      · exact hd h
    · exact hd h
  | conv a iha =>
    intro y h
    have hd : y ∈ exprVars (foldE _ a) → y ∈ exprVars a := iha
    simp only [foldE] at h
    split at h
    · rcases mkConst_cases .. with h' | h' <;> rw [h'] at h
      · simp [exprVars] at h
      · exact hd h
    · exact hd h
  | fneg a iha => intro y h; exact iha h
  | fcmp op a b iha ihb =>
    intro y h
    simp only [foldE, exprVars, List.mem_append] at h ⊢; exact Or.imp iha ihb h
  | ftruth a iha => intro y h; exact iha h
  | itof a iha => intro y h; exact iha h
  | ftoi a iha => intro y h; exact iha h
  | _ => intro y h; exact h

theorem varsSub_foldRw (f : Func) : VarsSub (foldRw f) := by
  intro t e y h
  unfold foldRw at h; split at h
  · exact exprVars_foldE e h
  · exact h

theorem funcRefs_fold (f : Func) : funcRefs (mapFunc (foldRw f) f) = funcRefs f :=
  funcRefs_map (exprRefs_foldRw f) f

/-! ## The contract -/

theorem fold_pre (g : Cfg.Unit) (h : Pre g) : Pre (fold.unit g) := by
  rw [fold_unit]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact funcOk_map _ (h.ok f hf)
  · intro f' hf' lb hlb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := (mem_mapFunc_blocks _).mp hlb
    exact h.nodup f hf (l, blk) hm
  · intro f' hf' d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact h.prog.slotPos f hf d hd
  · intro f' hf' l blk' hm i' hi'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks _).mp hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hi'
    exact (callTyped_map _ i).mpr (h.prog.calls f hf l blk hm' i hi)
  · intro f' hf' l blk' hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨blk, hm', rfl⟩ := (mem_mapFunc_blocks _).mp hm
    exact (retTyped_map _ f blk.term).mpr (h.prog.rets f hf l blk hm')
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact funcDisc_map _ (h.slots f hf)

theorem fold_refs (g : Cfg.Unit) (k : RefKey) : Refs (fold.unit g) k ↔ Refs g k := by
  rw [fold_unit]
  simp only [Refs, List.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hk⟩
    exact ⟨f, hf, by rwa [funcRefs_fold] at hk⟩
  · rintro ⟨f, hf, hk⟩
    exact ⟨_, ⟨f, hf, rfl⟩, by rwa [funcRefs_fold]⟩

theorem fold_defines (g : Cfg.Unit) (r : SymRef) : Defines (fold.unit g) r ↔ Defines g r := by
  rw [fold_unit]
  simp only [Defines, List.mem_map]
  constructor
  · rintro (⟨_, ⟨f, hf, rfl⟩, hn⟩ | hy)
    · exact .inl ⟨f, hf, hn⟩
    · exact .inr hy
  · rintro (⟨f, hf, hn⟩ | hy)
    · exact .inl ⟨_, ⟨f, hf, rfl⟩, hn⟩
    · exact .inr hy

theorem fold_foreign (g : Cfg.Unit) (k : SymRef × ForeignKind) : Foreign (fold.unit g) k ↔ Foreign g k := by
  obtain ⟨r, _ | _⟩ := k <;> simp only [Foreign, fold_refs, fold_defines, Pass.unit_imports]

/-- **Which units of a link a pass transformed** (`Pass.Some`): unit `u`
is `P.unit` of the input's if `ap u`, and the input's otherwise. -/
theorem some_spec {P : Pass} {gs gs' : List Cfg.Unit} (h : P.Some gs gs') :
    ∃ ap : Nat → Bool, ∀ u, gs'[u]? = gs[u]?.map fun g => if ap u then P.unit g else g := by
  induction h with
  | nil => exact ⟨fun _ => false, fun u => by simp⟩
  | keep _ ih =>
    obtain ⟨ap, hap⟩ := ih
    refine ⟨fun u => match u with | 0 => false | u + 1 => ap u, fun u => ?_⟩
    cases u with
    | zero => simp
    | succ u => simpa using hap u
  | apply _ _ ih =>
    obtain ⟨ap, hap⟩ := ih
    refine ⟨fun u => match u with | 0 => true | u + 1 => ap u, fun u => ?_⟩
    cases u with
    | zero => simp
    | succ u => simpa using hap u

/-- **The units after folding are their input, rewritten**: unit `u`'s
functions by `foldRw` if the pass transformed it, by the identity
otherwise. -/
theorem fold_rwOk {gs gs' : List Cfg.Unit} (h : fold.Some gs gs') :
    ∃ K, RwOk K gs gs' := by
  obtain ⟨ap, hap⟩ := some_spec h
  have hhead : gs'.map unitHead = gs.map unitHead := by
    apply List.ext_getElem?
    intro u
    simp only [List.getElem?_map, hap u, Option.map_map]
    cases gs[u]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some, Function.comp_apply]
      split
      · rw [fold_unit]; simp [unitHead, List.map_map, Function.comp_def, funcHead]
      · rfl
  refine ⟨fun u f => if ap u then foldRw f else fun _ e => e, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u f X ρ t e
    split
    · exact eval_foldRw f X ρ t e
    · rfl
  · rw [← syms_heads gs', hhead, syms_heads]
  · apply List.ext_getElem?
    intro u
    simp only [List.getElem?_map, hap u, Option.map_map]
    cases gs[u]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some, Function.comp_apply]
      split
      · rw [fold_unit]
      · rfl
  · intro u sym
    simp only [Cfg.funcIn, hap u]
    cases gs[u]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some]
      split
      · next hu =>
        rw [fold_unit]
        simp only [List.find?_map, Function.comp_def, mapFunc_name]
      · simp [mapFunc_id]

/-- **Constant folding meets the pass contract.** -/
theorem fold_correct : fold.Correct where
  header g f := by rw [fold_func]; rfl
  pre := fold_pre
  refs g k := (fold_refs g k).mp
  imports g k := (fold_foreign g k).mpr
  keepsSsa g _ h := by
    rw [fold_unit]
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact ssaIntF_map (varsSub_foldRw f) (h f hf)
  correct gs gs' E m₀ _ _ hs := by
    obtain ⟨K, hK⟩ := fold_rwOk hs
    exact hK.refines E (ModelOnly gs) (.wait [] m₀, [])

end VerifiedCC.Proof.Opt
