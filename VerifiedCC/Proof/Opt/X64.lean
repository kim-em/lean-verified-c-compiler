/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Fold
import VerifiedCC.Proof.Opt.CmpBranchCode
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Prune.Basic

/-!
# The x86-64 back end's obligation on the passes

docs/design/OPT.md, section 2.1, *Back-end facts are separate*.
`ShapeExtra` (x86-64 selection's own premise) and `progExtra` (with the
x86-64 frame's slot alignments) are the checks after the middle end
(`checkLinearised`), not part of `Opt.Pre`: each back end adds its own
preservation obligation for its pass list. `X64Keeps P` is x86-64's;
`schedule_x64Keeps` proves it of every pass of the schedule (constant
folding's is `fold_x64Keeps`: a rewrite in place keeps every check that
reads only the code's shape, types, slots and the temporaries of branch
arguments, and folding keeps the slots an expression names and its
temporaries; compare-and-branch's is `cmpbr_x64Keeps`: it drops an
assignment and moves its comparison, with its slots, to the branch,
whose edges it keeps), and `runOn_x64` carries the checks through the passes of
a level.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Opt
open VerifiedCC.Backend.X64.Select (ShapeExtra FuncExtra exprSlots argsSlots instrSlots instSlots termSlots blockSlots
  instExtra termExtra scaleOkB isTempArg paramOkB)

/-- **x86-64's obligation**: the pass keeps the checks after the middle
end. -/
def X64Keeps (P : Pass) : Prop :=
  ∀ g, Backend.X64.Select.ShapeExtra g → progExtra g = true →
    Backend.X64.Select.ShapeExtra (P.unit g) ∧ progExtra (P.unit g) = true

/-- Folding keeps the slots an expression names. -/
theorem exprSlots_foldE : ∀ {t : Sty} (e : Expr t), exprSlots (foldE t e) = exprSlots e := by
  intro t e
  have hc : ∀ {w s} {a : Expr (.int w s)} {x}, lit (foldE _ a) = some x → exprSlots (foldE _ a) = [] := by
    intro w s a x h; obtain ⟨v, hv⟩ := lit_eq_some h; rw [hv]; rfl
  induction e with
  | bin op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := hc hx; have hb := hc hy
      split
      · rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprSlots]
      · simp only [exprSlots, iha, ihb]
    · simp only [exprSlots, iha, ihb]
  | shift op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := hc hx; have hb := hc hy
      split
      · rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprSlots]
      · simp only [exprSlots, iha, ihb]
    · simp only [exprSlots, iha, ihb]
  | un op a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := hc hx
      split
      · rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprSlots]
      · simp only [exprSlots, iha]
    · simp only [exprSlots, iha]
  | cmp op a b iha ihb =>
    simp only [foldE]
    split
    · next x y hx hy =>
      have ha := hc hx; have hb := hc hy
      rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprSlots]
    · simp only [exprSlots, iha, ihb]
  | lnot a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := hc hx
      rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprSlots]
    · simp only [exprSlots, iha]
  | conv a iha =>
    simp only [foldE]
    split
    · next x hx =>
      have ha := hc hx
      rcases mkConst_cases .. with h | h <;> rw [h] <;> simp_all [exprSlots]
    · simp only [exprSlots, iha]
  | fneg a iha => simp [foldE, exprSlots, iha]
  | fcmp op a b iha ihb => simp [foldE, exprSlots, iha, ihb]
  | ftruth a iha => simp [foldE, exprSlots, iha]
  | itof a iha => simp [foldE, exprSlots, iha]
  | ftoi a iha => simp [foldE, exprSlots, iha]
  | _ => rfl

/-! ### A rewrite in place and x86-64's checks -/

section
variable {k : (t : Sty) → Expr t → Expr t}

theorem argsSlots_map (hS : ∀ t (e : Expr t), exprSlots (k t e) = exprSlots e) :
    ∀ args : List AExpr, argsSlots (mapArgs k args) = argsSlots args
  | [] => rfl
  | ⟨_, e⟩ :: args => by
    have ih := argsSlots_map hS args
    simp only [mapArgs, List.map_cons, argsSlots, hS] at ih ⊢
    rw [ih]

theorem blockSlots_map (hS : ∀ t (e : Expr t), exprSlots (k t e) = exprSlots e) (b : Cfg.Block) :
    blockSlots (mapBlock k b) = blockSlots b := by
  have hi : ∀ i : Cfg.Inst, instSlots (mapInst k i) = instSlots i := by
    intro i
    rcases i with i | _ | _ | _ | _
    · cases i with
      | call dst f sig args => cases f <;> simp [mapInst, mapInstr, mapCallee, instSlots, instrSlots, hS, argsSlots_map hS]
      | _ => simp [mapInst, mapInstr, instSlots, instrSlots, hS]
    · rfl
    · rfl
    · simp [mapInst, instSlots, hS, List.flatMap_map]
    · simp [mapInst, instSlots, hS]
  have ht : ∀ t : Cfg.Term, termSlots (mapTerm k t) = termSlots t := by
    intro t
    rcases t with _ | _ | v | _
    · simp [mapTerm, mapEdge, termSlots, argsSlots_map hS]
    · simp [mapTerm, mapEdge, termSlots, argsSlots_map hS, hS]
    · rcases v with _ | ⟨_, _⟩ <;> simp [mapTerm, termSlots, hS]
    · rfl
  simp only [blockSlots, mapBlock, List.flatMap_map, hi, ht]

theorem sigOk_map (i : IR.Instr) : (mapInstr k i).sigOk = i.sigOk := by
  cases i <;> simp [mapInstr, Instr.sigOk, mapArgs_fst]

theorem instExtra_map (i : Cfg.Inst) : instExtra (mapInst k i) = instExtra i := by
  rcases i with i | _ | _ | _ | _
  · simp only [mapInst, instExtra, sigOk_map]
    cases i <;> rfl
  all_goals rfl

theorem termExtra_map (hT : ∀ t (x : Temp t), k t (.temp x) = .temp x) {t : Cfg.Term} (h : termExtra t = true) :
    termExtra (mapTerm k t) = true := by
  have ha : ∀ args : List AExpr, args.all isTempArg = true → (mapArgs k args).all isTempArg = true := by
    intro args h
    simp only [mapArgs, List.all_map, List.all_eq_true, Function.comp_apply] at h ⊢
    intro a ha
    have := h a ha
    obtain ⟨t, e⟩ := a
    cases e <;> simp_all [isTempArg]
  cases t with
  | branch c tE fE =>
    simp only [mapTerm, mapEdge, termExtra, Bool.and_eq_true] at h ⊢
    exact ⟨ha _ h.1, ha _ h.2⟩
  | ret v first => simpa [mapTerm, termExtra] using h
  | _ => rfl

end

theorem exprSlots_foldRw (f : Cfg.Func) (t : Sty) (e : Expr t) : exprSlots (foldRw f t e) = exprSlots e := by
  unfold foldRw; split
  · exact exprSlots_foldE e
  · rfl

theorem foldRw_temp (f : Cfg.Func) (t : Sty) (x : Temp t) : foldRw f t (.temp x) = .temp x := by
  unfold foldRw; split <;> rfl

/-- **Constant folding keeps x86-64's checks after the middle end.** -/
theorem fold_x64Keeps : X64Keeps fold := by
  intro g h₁ h₂
  rw [fold_unit]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f' hf' lb hlb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := (mem_mapFunc_blocks _).mp hlb
    exact h₁.blockParams f hf (l, blk) hm
  · intro f' hf' lb hlb s hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := (mem_mapFunc_blocks _).mp hlb
    rw [blockSlots_map (exprSlots_foldRw f)] at hs
    exact h₁.slotRefs f hf (l, blk) hm s hs
  · simpa [List.map_map, Function.comp_def] using h₁.names
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have hx := h₁.funcs f hf
    refine ⟨?_, ?_, hx.params, hx.dyns⟩
    · intro lb hlb i' hi'
      obtain ⟨l, blk'⟩ := lb
      obtain ⟨blk, hm, rfl⟩ := (mem_mapFunc_blocks _).mp hlb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hi'
      rw [instExtra_map]; exact hx.insts (l, blk) hm i hi
    · intro lb hlb
      obtain ⟨l, blk'⟩ := lb
      obtain ⟨blk, hm, rfl⟩ := (mem_mapFunc_blocks _).mp hlb
      exact termExtra_map (foldRw_temp f) (hx.terms (l, blk) hm)
  · simp only [progExtra, List.all_map, List.all_eq_true, Function.comp_apply, Bool.and_eq_true] at h₂ ⊢
    intro f hf
    obtain ⟨h1, h2⟩ := h₂ f hf
    refine ⟨h1, ?_⟩
    intro lb hlb
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := (mem_mapFunc_blocks _).mp hlb
    obtain ⟨h3, h4⟩ := h2 (l, blk) hm
    refine ⟨?_, ?_⟩
    · simp only [mapBlock] at h3 ⊢
      intro i' hi'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hi'
      have := h3 i hi
      rcases i with i | _ | _ <;> simp_all [callTypedB, mapInst, sigOk_map]
    · rcases blk with ⟨ps, body, t⟩
      rcases t with _ | _ | v | _ <;> try rfl
      rcases v with _ | ⟨_, _⟩
      · rfl
      · simp only [mapBlock, mapTerm, retTypedB] at h4 ⊢; exact h4

/-! ### Compare-and-branch and x86-64's checks -/

theorem blockSlots_cbB (en : Bool) (f : Cfg.Func) (b : Cfg.Block) {s : SlotId}
    (h : s ∈ blockSlots (cbB en f b)) : s ∈ blockSlots b := by
  rcases cbC_cases en f b.body b.term with he | ⟨y, w, sg, op, a, c, tE, fE, body', -, h1, h2, -, he⟩
  · simpa only [blockSlots, cbB, he] using h
  · simp only [blockSlots, cbB, he] at h
    rw [blockSlots, h1, h2]
    simp only [termSlots, exprSlots, instSlots, instrSlots, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, List.nil_append] at h ⊢
    rcases h with h | ((h | h) | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem termExtra_cbC (en : Bool) (f : Cfg.Func) (body : List Cfg.Inst) (t : Cfg.Term) :
    termExtra (cbC en f body t).2 = termExtra t := by
  rcases cbC_cases en f body t with he | ⟨y, w, sg, op, a, c, tE, fE, body', -, -, rfl, -, he⟩
  · rw [he]
  · rw [he]; rfl

theorem retTypedB_cbC (en : Bool) (f fn : Cfg.Func) (body : List Cfg.Inst) (t : Cfg.Term) :
    retTypedB fn (cbC en f body t).2 = retTypedB fn t := by
  rcases cbC_cases en f body t with he | ⟨y, w, sg, op, a, c, tE, fE, body', -, -, rfl, -, he⟩
  · rw [he]
  · rw [he]; rfl

/-- **Compare-and-branch keeps x86-64's checks after the middle end**: it
keeps the block parameters, names and headers, keeps or drops
instructions, and moves a comparison's slots from its assignment to its
branch, whose edges it keeps. -/
theorem cmpbr_x64Keeps : X64Keeps cmpbr := by
  intro g h₁ h₂
  rw [cmpbr_unit]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f' hf' lb hlb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := mem_cbF_blocks.mp hlb
    exact h₁.blockParams f hf (l, blk) hm
  · intro f' hf' lb hlb s hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := mem_cbF_blocks.mp hlb
    exact h₁.slotRefs f hf (l, blk) hm s (blockSlots_cbB _ f blk hs)
  · simpa [List.map_map, Function.comp_def] using h₁.names
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have hx := h₁.funcs f hf
    refine ⟨?_, ?_, hx.params, hx.dyns⟩
    · intro lb hlb i hi
      obtain ⟨l, blk'⟩ := lb
      obtain ⟨blk, hm, rfl⟩ := mem_cbF_blocks.mp hlb
      exact hx.insts (l, blk) hm i (cbC_sub hi)
    · intro lb hlb
      obtain ⟨l, blk'⟩ := lb
      obtain ⟨blk, hm, rfl⟩ := mem_cbF_blocks.mp hlb
      simp only [cbB, termExtra_cbC]
      exact hx.terms (l, blk) hm
  · simp only [progExtra, List.all_map, List.all_eq_true, Function.comp_apply, Bool.and_eq_true] at h₂ ⊢
    intro f hf
    obtain ⟨h1, h2⟩ := h₂ f hf
    refine ⟨h1, ?_⟩
    intro lb hlb
    obtain ⟨l, blk'⟩ := lb
    obtain ⟨blk, hm, rfl⟩ := mem_cbF_blocks.mp hlb
    obtain ⟨h3, h4⟩ := h2 (l, blk) hm
    refine ⟨fun i hi => h3 i (cbC_sub hi), ?_⟩
    simp only [cbB, retTypedB_cbC]
    exact h4

theorem schedule_x64Keeps : ∀ P ∈ schedule, X64Keeps P := by
  intro P h
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact fold_x64Keeps
  · exact cmpbr_x64Keeps

theorem foldl_x64 : ∀ (qs : List Pass), (∀ P ∈ qs, X64Keeps P) → ∀ g,
    Backend.X64.Select.ShapeExtra g → progExtra g = true →
      Backend.X64.Select.ShapeExtra (qs.foldl (fun g P => P.unit g) g) ∧
        progExtra (qs.foldl (fun g P => P.unit g) g) = true
  | [], _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | P :: qs, h, g, h₁, h₂ => by
    obtain ⟨h₁', h₂'⟩ := h P List.mem_cons_self g h₁ h₂
    exact foldl_x64 qs (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) _ h₁' h₂'

/-- The checks after the middle end hold through the passes of a level. -/
theorem runOn_x64 (ps : List Pass) (h : ∀ P ∈ ps, X64Keeps P) (o : Opts) {g : Cfg.Unit}
    (h₁ : Backend.X64.Select.ShapeExtra g) (h₂ : progExtra g = true) :
    Backend.X64.Select.ShapeExtra (runOn ps o g) ∧ progExtra (runOn ps o g) = true :=
  foldl_x64 _ (fun P hP => h P (List.mem_filter.mp hP).1) g h₁ h₂

/-- A unit with `ShapeExtra` has no dynamic function (`FuncExtra.dyns`,
and `instExtra` refuses the dynamic instructions), so the prune returns
it. -/
theorem prune_of_shapeExtra {g : Cfg.Unit} (h : ShapeExtra g) : Cfg.prune g = g := by
  refine Proof.Prune.prune_static fun f hf => ?_
  have hx := h.funcs f hf
  have hb : (f.blocks.any fun lb => lb.2.body.any Cfg.Inst.isDyn) = false := by
    rw [List.any_eq_false]; intro lb hlb
    rw [Bool.not_eq_true, List.any_eq_false]; intro i hi
    have := hx.insts lb hlb i hi
    cases i <;> simp_all [Cfg.Inst.isDyn, Backend.X64.Select.instExtra]
  simp [Cfg.Func.hasDyn, hx.dyns, hb]

theorem shapeExtra_prune {g : Cfg.Unit} (h : ShapeExtra g) : ShapeExtra (Cfg.prune g) := by
  rw [prune_of_shapeExtra h]; exact h

theorem progExtra_prune {g : Cfg.Unit} (hs : ShapeExtra g) (h : progExtra g = true) : progExtra (Cfg.prune g) = true := by
  rw [prune_of_shapeExtra hs]; exact h

/-- The checks after the middle end at a level follow from those of
`middle`. -/
theorem middleAt_x64 (o : Opts) {lc : Lc.Unit} (h₁ : Backend.X64.Select.ShapeExtra (middle lc))
    (h₂ : progExtra (middle lc) = true) :
    Backend.X64.Select.ShapeExtra (middleAt o lc) ∧ progExtra (middleAt o lc) = true := by
  unfold middleAt
  rw [run_eq_runOn]
  have h := runOn_x64 schedule schedule_x64Keeps o h₁ h₂
  rw [prune_of_shapeExtra h.1]
  exact h

end VerifiedCC.Proof.Opt
