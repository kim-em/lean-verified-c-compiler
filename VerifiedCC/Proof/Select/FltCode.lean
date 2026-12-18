/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Refs

/-!
# Selected code with no floating instruction

Emission has no sequence for a floating `Mx` instruction yet
(`Mx.Instr.isFlt`) and refuses a unit that has one (`Emit.unitChecks`).
Selection gives none to code with no floating operation (`exprFltFree`,
`instrFltFree`, `termFltFree`): a pattern that matches such code has no
floating constructor (`matchAt_fltFree`, `matchI_fltFree`), and the code
of a rule whose pattern has none has no floating instruction
(`Rule.flt_ok`). The pipeline's `funcFltFree` (part of `ShapeExtra`)
keeps floating operations out of the selected functions until emission
takes them (docs/design/FLOATS.md, section 16).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR Rules

/-- Code with no floating instruction. -/
def NoFlt (is : List Mx.Instr) : Prop := ∀ i ∈ is, i.isFlt = false

theorem NoFlt.nil : NoFlt [] := fun _ h => nomatch h

theorem NoFlt.append {a b : List Mx.Instr} (ha : NoFlt a) (hb : NoFlt b) : NoFlt (a ++ b) := by
  intro i h; rcases List.mem_append.1 h with h | h
  · exact ha i h
  · exact hb i h

theorem NoFlt.one {i : Mx.Instr} (h : i.isFlt = false) : NoFlt [i] := by
  intro i' h'; rw [List.mem_singleton] at h'; subst h'; exact h

/-- A binding with no floating operation. -/
def _root_.VerifiedCC.Backend.X64.Rules.Bound.FltFree : Bound → Prop
  | .expr _ e _ => exprFltFree e = true
  | .addr p => exprFltFree p = true
  | _ => True

/-- A pattern that matches an expression with no floating operation has
no floating constructor, nor has any hole's expression a floating
operation. -/
theorem matchAt_fltFree : ∀ (p : Pat) (t : Sty) (e : Expr t) (m : Match), p.matchAt t e = some m →
    exprFltFree e = true → p.fltFree = true ∧ ∀ b ∈ m.holes, b.FltFree := by
  intro p
  induction p with
  | expr | reg =>
    intro t e m h he; simp only [Pat.matchAt, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact he⟩
  | addr =>
    intro t e m h he
    cases t with
    | ptr =>
      simp only [Pat.matchAt, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact he⟩
    | int | flt => cases e <;> simp [Pat.matchAt] at h
  | temp t' | const _ _ =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; trivial⟩
    · cases h
  | bin _ _ _ pa pb iha ihb | cmp _ _ _ pa pb iha ihb | shift _ _ _ _ _ pa pb iha ihb =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [both_eq_some] at h
      obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
      simp only [exprFltFree, Bool.and_eq_true] at he
      obtain ⟨ha, hha⟩ := iha _ _ _ h₁ he.1
      obtain ⟨hb, hhb⟩ := ihb _ _ _ h₂ he.2
      refine ⟨by simp [Pat.fltFree, ha, hb], fun b hm => ?_⟩
      simp only [Match.append_holes, List.mem_append] at hm
      exact hm.elim (hha b) (hhb b)
    · cases h
  | un _ _ _ pa ih | lnot _ _ pa ih | conv _ _ _ _ pa ih =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    split at h
    · simp only [exprFltFree] at he
      obtain ⟨ha, hh⟩ := ih _ _ _ h he
      exact ⟨by simp [Pat.fltFree, ha], hh⟩
    · cases h
  | fconst | fneg | fcmp | ftruth | itof | ftoi =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq] at h
    all_goals simp [exprFltFree] at he
  | sym | slot | null =>
    intro t e m h he
    cases e <;> simp only [Pat.matchAt, reduceCtorEq, Option.some.injEq] at h
    all_goals subst h
    all_goals exact ⟨rfl, fun _ h => nomatch h⟩
  | set | load | store | init | ptrAdd | ptrCmp | ptrDiff | ptrToInt | intToPtr | ptrTruth | copy | farith | fconv =>
    intro t e m h; cases e <;> simp [Pat.matchAt] at h

theorem matchE_fltFree {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchE e = some m)
    (he : exprFltFree e = true) : p.fltFree = true ∧ ∀ b ∈ m.holes, b.FltFree :=
  matchAt_fltFree p t e m h he

/-- A pattern that matches an instruction with no floating operation has
no floating constructor, nor has any hole's expression a floating
operation. -/
theorem matchI_fltFree {p : Pat} {i : IR.Instr} {m : Match} (h : p.matchI i = some m)
    (hi : instrFltFree i = true) : p.fltFree = true ∧ ∀ b ∈ m.holes, b.FltFree := by
  cases p <;> cases i <;> simp only [Pat.matchI, reduceCtorEq] at h
  all_goals (try (split at h <;> try contradiction))
  all_goals (try simp only [withMeta_eq_some, both_eq_some] at h)
  all_goals simp only [instrFltFree, Bool.and_eq_true] at hi
  all_goals first
    | (obtain ⟨m', ⟨m₁, h₁, m₂, h₂, rfl⟩, rfl⟩ := h
       obtain ⟨ha, hha⟩ := matchE_fltFree h₁ hi.1
       obtain ⟨hb, hhb⟩ := matchE_fltFree h₂ hi.2
       refine ⟨by simp [Pat.fltFree, ha, hb], fun b hm => ?_⟩
       simp only [Match.append_holes, List.nil_append, List.mem_append] at hm
       exact hm.elim (hha b) (hhb b))
    | (obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := h
       obtain ⟨ha, hha⟩ := matchE_fltFree h₁ hi.1
       obtain ⟨hb, hhb⟩ := matchE_fltFree h₂ hi.2
       refine ⟨by simp [Pat.fltFree, ha, hb], fun b hm => ?_⟩
       simp only [Match.append_holes, List.mem_append] at hm
       exact hm.elim (hha b) (hhb b))
    | (obtain ⟨m₁, h₁, rfl⟩ := h
       obtain ⟨h₁, h₂⟩ := matchE_fltFree h₁ hi
       exact ⟨by simp [Pat.fltFree, h₁], by simpa using h₂⟩)
    | exact ⟨by simp [Pat.fltFree, (matchE_fltFree h hi).1], (matchE_fltFree h hi).2⟩

/-! ### Tiles -/

theorem toReg_noFlt {x : Tile} (h : NoFlt x.1) : NoFlt (toReg x).1 := by
  obtain ⟨is, o, k'⟩ := x
  cases o with
  | reg r => exact h
  | imm v => exact h.append (NoFlt.one rfl)
  | mem a => exact h.append (NoFlt.one rfl)

theorem tileHole_noFlt (T : ETiler) (b : Bound)
    (hT : ∀ t (e : Expr t) k, sizeOf e ≤ b.size → exprFltFree e = true → NoFlt (T t e k).1)
    (hb : b.FltFree) (k : Nat) : NoFlt (tileHole T b k).1 := by
  cases b with
  | expr t e r =>
    have h1 := hT t e k (Nat.le_refl _) hb
    cases r
    · exact h1
    · exact toReg_noFlt h1
  | addr p =>
    cases p with
    | sym g => exact NoFlt.nil
    | slot s => exact NoFlt.nil
    | _ => exact toReg_noFlt (hT _ _ k (Nat.le_refl _) hb)
  | temp => exact NoFlt.nil
  | const => exact NoFlt.nil

theorem tileHoles_noFlt (T : ETiler) :
    ∀ (l : List Bound), (∀ b ∈ l, ∀ t (e : Expr t) k, sizeOf e ≤ b.size → exprFltFree e = true →
      NoFlt (T t e k).1) → (∀ b ∈ l, b.FltFree) → ∀ k, NoFlt (tileHoles T l k).1
  | [], _, _, _ => NoFlt.nil
  | b :: l, hT, hb, k => by
    rw [tileHoles_cons]
    exact (tileHole_noFlt T b (hT b (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..)) k).append
      (tileHoles_noFlt T l (fun b' h => hT b' (List.mem_cons_of_mem _ h))
        (fun b' h => hb b' (List.mem_cons_of_mem _ h)) _)

theorem code_noFlt (r : Rule) (hp : r.pat.fltFree = true) (m : Match) (os : Operands) (d : Dest) (k : Nat) :
    NoFlt ((r.code m os d k).1.map (·.val)) := by
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
  exact r.flt_ok hp m os d k c hc

theorem selExpr_noFlt_lt (opt : List Rule) : ∀ (n : Nat) {t : Sty} (e : Expr t), sizeOf e < n → ∀ k,
    exprFltFree e = true → NoFlt (selExpr opt e k).1
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, e, hn, k, he => by
    obtain ⟨s, hsig⟩ := sigOf_expr_table e
    rw [selExpr_eq (hs := hsig)]
    dsimp only
    generalize pick opt e s hsig = p
    obtain ⟨hp, hb⟩ := matchE_fltFree (matchTop_matchE p.hmatch) he
    have hholes := tileHoles_noFlt (ET opt) p.m.holes (fun b hb t' e' k' he' hf =>
      selExpr_noFlt_lt opt n e' (by have := Pick.hole_lt p hb he'; omega) k' hf) hb k
    obtain ⟨⟨ih, os, k₁⟩, hx⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hx] at hholes ⊢
    exact hholes.append (code_noFlt p.rule hp p.m os .none k₁)

theorem selExpr_noFlt (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) (he : exprFltFree e = true) :
    NoFlt (selExpr opt e k).1 :=
  selExpr_noFlt_lt opt _ e (Nat.lt_succ_self _) k he

theorem toReg_selExpr_noFlt (opt : List Rule) {t : Sty} (e : Expr t) (k : Nat) (he : exprFltFree e = true) :
    NoFlt (toReg (ET opt t e k)).1 :=
  toReg_noFlt (selExpr_noFlt opt e k he)

theorem selArgs_noFlt (opt : List Rule) : ∀ (es : List AExpr) (k : Nat), (∀ a ∈ es, exprFltFree a.2 = true) →
    NoFlt (selArgs (ET opt) es k).1
  | [], _, _ => NoFlt.nil
  | ⟨t, e⟩ :: es, k, h => by
    simp only [selArgs]
    exact (toReg_selExpr_noFlt opt e k (h _ (List.mem_cons_self ..))).append
      (selArgs_noFlt opt es _ fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem tileInstr_noFlt (opt : List Rule) (i : IR.Instr) (hi : instrFltFree i = true) (k : Nat) :
    NoFlt (tileInstr opt i k).1 := by
  unfold tileInstr
  split
  · rename_i s hsig
    dsimp only
    generalize ipick opt i s hsig = p
    obtain ⟨hp, hb⟩ := matchI_fltFree p.hmatch hi
    have hholes := tileHoles_noFlt (ET opt) p.m.holes (fun _ _ _ e k _ hf => selExpr_noFlt opt e k hf) hb k
    obtain ⟨⟨ih, os, k₁⟩, hx⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hx] at hholes ⊢
    exact hholes.append (code_noFlt p.rule hp p.m os _ k₁)
  · exact NoFlt.nil
  · exact NoFlt.nil

/-- An instruction with no floating operation selects to no floating
instruction. -/
theorem selInstr_noFlt (opt : List Rule) (i : IR.Instr) (hi : instrFltFree i = true) (k : Nat) :
    NoFlt (selInstr opt i k).1 := by
  cases i with
  | call dst f sig args =>
    simp only [instrFltFree, Bool.and_eq_true, List.all_eq_true] at hi
    obtain ⟨⟨hf, hs⟩, ha⟩ := hi
    have hr : sig.ret.all (!·.isFlt) = true := by
      simp only [sigFltFree, Bool.and_eq_true] at hs; exact hs.2
    cases f with
    | direct g =>
      rw [selInstr_direct _ _ _ _ _ hr]
      exact (selArgs_noFlt opt args k ha).append (NoFlt.one rfl)
    | indirect p =>
      rw [selInstr_indirect _ _ _ _ _ hr]
      exact ((toReg_selExpr_noFlt opt p k hf).append (selArgs_noFlt opt args _ ha)).append (NoFlt.one rfl)
  | _ => rw [selInstr_tile opt (fun _ _ _ _ h => by cases h)]; exact tileInstr_noFlt opt _ hi k

theorem selInst_noFlt (opt : List Rule) (i : Cfg.Inst) (hi : instFltFree i = true) (k : Nat) :
    NoFlt (selInst opt i k).1 := by
  cases i with
  | op i => exact selInstr_noFlt opt i hi k
  | alloc _ | free _ => exact NoFlt.nil

theorem selBody_noFlt (opt : List Rule) : ∀ (is : List Cfg.Inst), (∀ i ∈ is, instFltFree i = true) → ∀ k,
    NoFlt (selBody opt is k).1
  | [], _, k => by rw [selBody_nil]; exact NoFlt.nil
  | i :: is, h, k => by
    rw [selBody_cons]
    exact (selInst_noFlt opt i (h i List.mem_cons_self) k).append
      (selBody_noFlt opt is (fun j hj => h j (List.mem_cons_of_mem _ hj)) _)

theorem selEdge_noFlt (opt : List Rule) (e : Cfg.Edge) (he : edgeFltFree e = true) (k : Nat) :
    NoFlt (selEdge (ET opt) e k).1 := by
  simp only [edgeFltFree, aexprFltFree, List.all_eq_true, Bool.and_eq_true] at he
  unfold selEdge
  exact selArgs_noFlt opt e.args k fun a ha => (he a ha).2

/-- A terminator with no floating operation selects to no floating
instruction. -/
theorem selTerm_noFlt (opt : List Rule) (t : Cfg.Term) (ht : termFltFree t = true) (k : Nat) :
    NoFlt (selTerm opt t k).1 := by
  cases t with
  | jump e => rw [selTerm_jump]; exact selEdge_noFlt opt e ht k
  | branch c t f =>
    simp only [termFltFree, Bool.and_eq_true] at ht
    rw [selTerm_branch]
    exact ((toReg_selExpr_noFlt opt c k ht.1.1).append (selEdge_noFlt opt t ht.1.2 _)).append
      (selEdge_noFlt opt f ht.2 _)
  | ret v =>
    cases v with
    | none => rw [selTerm_retNone]; exact NoFlt.nil
    | some v =>
      obtain ⟨t, e⟩ := v
      simp only [termFltFree, Option.all_some, aexprFltFree, Bool.and_eq_true, Bool.not_eq_true'] at ht
      rw [selTerm_ret _ _ ht.1]
      exact toReg_selExpr_noFlt opt e k ht.2
  | trap => rw [selTerm_trap]; exact NoFlt.nil

/-- A block with no floating operation selects to no floating
instruction. -/
theorem selBlock_noFlt (opt : List Rule) (b : Cfg.Block) (hi : ∀ i ∈ b.body, instFltFree i = true)
    (ht : termFltFree b.term = true) (k : Nat) : NoFlt (selBlock opt b k).1.body := by
  rw [selBlock_body]
  exact (selBody_noFlt opt b.body hi k).append (selTerm_noFlt opt b.term ht _)

theorem entryBlock_noFlt (f : Cfg.Func) : NoFlt (entryBlock f).body := by
  intro i hi
  simp only [entryBlock, zeroTemps, paramStores, List.mem_append, List.mem_map] at hi
  rcases hi with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl

/-- **A function with no floating operation** (`funcFltFree`) selects to
blocks with no floating instruction. -/
theorem selFunc_noFlt (opt : List Rule) {f : Cfg.Func} (hf : funcFltFree f = true) :
    ∀ lb ∈ (selFunc opt f).blocks, NoFlt lb.2.body := by
  simp only [funcFltFree, Bool.and_eq_true, List.all_eq_true] at hf
  intro lb hlb
  simp only [selFunc, List.mem_cons] at hlb
  rcases hlb with rfl | hlb
  · exact entryBlock_noFlt f
  · obtain ⟨l, mb⟩ := lb
    obtain ⟨b, k, hb, rfl⟩ := mem_selBlocks opt hlb
    have := hf.2 _ hb
    exact selBlock_noFlt opt b this.1.2 this.2 k

/-- **A unit whose functions pass `funcFltFree`** selects to one with no
floating instruction: the last conjunct of emission's `unitChecks`, and
only that one. -/
theorem selectWith_noFlt (opt : List Rule) {g : Cfg.Unit} (hg : ∀ f ∈ g.funcs, funcFltFree f = true) :
    ∀ f ∈ (selectWith opt g).funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, i.isFlt = false := by
  intro f hf
  simp only [selectWith, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact selFunc_noFlt opt (hg f₀ hf₀)

end VerifiedCC.Backend.X64.Select
