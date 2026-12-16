/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Live

/-!
# SSA form of `Cfg`, and a checker

docs/design/SSA.md, section 2. `Cfg.Ssa f` is stated in terms of the
function's paths: `f` is well formed (edge arity and types), every
temporary has at most one definition site (a parameter of one block, or
the destination of one instruction), and every use in a block reachable
from the entry is dominated by its temporary's definition site, if it has
one: a definition earlier in the same block (a parameter is before every
instruction), or a definition in another block that every path from the
entry to the use's block passes (`Dominates`). The use site of an edge
argument is the end of its source block. A temporary with no definition
site is defined at the entry, with the indeterminate value.

`Ssa.check` decides it, and `Ssa.check_sound` proves the check sound. It
computes the blocks reachable from the entry and their dominator sets by
the iterative data-flow formulation (`Dom(entry) = {entry}`, `Dom(b) =
{b} ∪ ⋂ Dom(p)` over the reachable predecessors `p`; Cooper and Torczon,
*Engineering a Compiler*, chapter 9; Appel, chapter 19), starting from
every reachable label and shrinking, so at the greatest solution. The
soundness proof reads neither iteration: the check verifies that the
reachable set contains the entry and is closed under the edges, and that
the dominator sets satisfy `Dom(entry) ⊆ {entry}` and `Dom(b) ⊆ {b} ∪
Dom(p)` for every reachable predecessor `p` of `b`, which every solution
satisfies, the greatest included. By induction on a path from the entry,
every label in `Dom(b)` is then on every path to `b`. Each iteration
terminates on its own measure (the labels not yet reached; the total
size of the dominator sets), with no fuel.
-/

namespace VerifiedCC.IR.Cfg

/-! ### The invariant -/

/-- `l'` is a successor of `l` in `f`. -/
def Succ (f : Func) (l l' : Label) : Prop := ∃ b, f.block l = some b ∧ ∃ e ∈ b.term.edges, e.target = l'

/-- A path of `f` from `l₀` to `l` along the terminators' edges, visiting
the labels `ls` (latest first, both ends included). -/
inductive Path (f : Func) (l₀ : Label) : List Label → Label → Prop
  | refl : Path f l₀ [l₀] l₀
  | step {ls : List Label} {l l' : Label} : Path f l₀ ls l → Succ f l l' → Path f l₀ (l' :: ls) l'

/-- `l` is reachable from the entry. -/
def Reachable (f : Func) (l : Label) : Prop := ∃ ls, Path f f.entry ls l

/-- `d` dominates `l`: every path from the entry to `l` passes `d`. -/
def Dominates (f : Func) (d l : Label) : Prop := ∀ ls, Path f f.entry ls l → d ∈ ls

/-- A definition site of `x`: a parameter of block `l` (`none`), or the
destination of the instruction at position `i` of its body (`some i`). -/
def DefAt (f : Func) (x : ATemp) (l : Label) : Option Nat → Prop
  | none => ∃ b, f.block l = some b ∧ x ∈ b.params
  | some i => ∃ b, f.block l = some b ∧ ∃ ins, b.body[i]? = some ins ∧ x ∈ ins.defs

/-- A use of `x` at position `i` of block `l`: by the instruction there,
or, at the body's length, by the terminator (its operands and its
edges' arguments, read before the transfer). -/
def UseAt (f : Func) (x : ATemp) (l : Label) (i : Nat) : Prop :=
  ∃ b, f.block l = some b ∧ ((∃ ins, b.body[i]? = some ins ∧ x ∈ ins.uses) ∨ (i = b.body.length ∧ x ∈ b.term.uses))

/-- A definition at `pos` comes before position `i` of its block. -/
def Before : Option Nat → Nat → Prop
  | none, _ => True
  | some j, i => j < i

/-- **SSA form** (docs/design/SSA.md, section 2). -/
structure Ssa (f : Func) : Prop where
  ok : FuncOk f
  /-- One definition site per temporary, and distinct block parameters. -/
  params : ∀ l b, f.block l = some b → b.params.Nodup
  oneDef : ∀ x l pos l' pos', DefAt f x l pos → DefAt f x l' pos' → l = l' ∧ pos = pos'
  /-- A definition dominates every reachable use. -/
  dom : ∀ x l i l' pos, Reachable f l → UseAt f x l i → DefAt f x l' pos →
    (l' = l ∧ Before pos i) ∨ (l' ≠ l ∧ Dominates f l' l)

/-- A unit in SSA form: every function is. -/
def Unit.Ssa (g : Unit) : Prop := ∀ f ∈ g.funcs, Cfg.Ssa f

namespace Ssa

/-! ### The checker -/

/-- The labels of the blocks of `f`. -/
def labels (f : Func) : List Label := f.blocks.map (·.1)

/-- The targets of block `l`'s edges. -/
def succs (f : Func) (l : Label) : List Label :=
  ((f.block l).map fun b => b.term.edges.map (·.target)).getD []

/-- One step of reachability: the labels that are the entry, in `r`, or
a successor of a label in `r`. -/
def reachStep (f : Func) (r : List Label) : List Label :=
  (labels f).filter fun l => l == f.entry || r.contains l || r.any fun p => (succs f p).contains l

/-- The blocks reachable from the entry, by iterating `reachStep` until
it adds nothing. -/
def reachLoop (f : Func) (r : List Label) : List Label :=
  if r.length < (reachStep f r).length then reachLoop f (reachStep f r) else reachStep f r
termination_by (labels f).length - r.length
decreasing_by
  have : (reachStep f r).length ≤ (labels f).length := List.length_filter_le _ _
  omega

def reach (f : Func) : List Label := reachLoop f []

/-- Dominator sets, one per label of `r`, in `r`'s order. -/
abbrev Doms := List (Label × List Label)

def Doms.get (D : Doms) (l : Label) : List Label := (D.lookup l).getD []

/-- The reachable predecessors of `b`. -/
def preds (f : Func) (r : List Label) (b : Label) : List Label := r.filter fun p => (succs f p).contains b

/-- One step of the dominator iteration: each set keeps the labels that
are its own block's, or (for a block other than the entry) in every
reachable predecessor's set. -/
def domStep (f : Func) (r : List Label) (D : Doms) : Doms :=
  D.map fun (b, ds) => (b, ds.filter fun d =>
    d == b || (b != f.entry && (preds f r b).all fun p => (D.get p).contains d))

def Doms.size (D : Doms) : Nat := (D.map (·.2.length)).sum

theorem domStep_size_le (f : Func) (r : List Label) (D : Doms) : (domStep f r D).size ≤ D.size := by
  unfold domStep Doms.size
  generalize hg : (fun (x : Label × List Label) => (x.1, x.2.filter fun d =>
    d == x.1 || (x.1 != f.entry && (preds f r x.1).all fun p => (D.get p).contains d))) = g
  have key : ∀ x, (g x).2.length ≤ x.2.length := by
    intro x; rw [← hg]; exact List.length_filter_le _ _
  clear hg
  induction D with
  | nil => simp
  | cons x D ih => simp only [List.map_cons, List.map_map, List.sum_cons] at ih ⊢; have := key x; omega

/-- The dominator iteration, until the sets stop shrinking. -/
def domLoop (f : Func) (r : List Label) (D : Doms) : Doms :=
  if (domStep f r D).size < D.size then domLoop f r (domStep f r D) else domStep f r D
termination_by D.size

/-- The dominator sets of the reachable blocks, from every reachable
label (the greatest solution). -/
def doms (f : Func) (r : List Label) : Doms := domLoop f r (r.map fun b => (b, r))

/-- Every definition site of `f`, with its temporary. -/
def defSites (f : Func) : List (ATemp × Label × Option Nat) :=
  f.blocks.flatMap fun lb =>
    lb.2.params.map (fun x => (x, lb.1, none)) ++
      lb.2.body.zipIdx.flatMap fun (ins, i) => ins.defs.map fun x => (x, lb.1, some i)

def beforeB : Option Nat → Nat → Bool
  | none, _ => true
  | some j, i => decide (j < i)

/-- A use of `x` at position `i` of block `l` is dominated by its
definition, if it has one. -/
def useOk (f : Func) (D : Doms) (l : Label) (i : Nat) (x : ATemp) : Bool :=
  match (defSites f).find? (·.1 == x) with
  | none => true
  | some (_, l', pos) => (l' == l && beforeB pos i) || (l' != l && (D.get l).contains l')

/-- **The SSA checker.** -/
def check (f : Func) : Bool :=
  let r := reach f
  let D := doms f r
  checkFunc f && decide ((defSites f).map (·.1)).Nodup &&
    r.contains f.entry && r.all (fun l => (succs f l).all r.contains) &&
    (D.get f.entry).all (· == f.entry) &&
    r.all (fun b => (preds f r b).all fun p => (D.get b).all fun d => d == b || (D.get p).contains d) &&
    f.blocks.all fun lb => !r.contains lb.1 ||
      (lb.2.body.zipIdx.all fun (ins, i) => ins.uses.all (useOk f D lb.1 i)) &&
        lb.2.term.uses.all (useOk f D lb.1 lb.2.body.length)

/-- Decide SSA form of a unit. -/
def checkUnit (g : Unit) : Bool := g.funcs.all check

/-! ### Soundness -/

section
variable {f : Func}

theorem mem_succs {l l' : Label} (h : Succ f l l') : l' ∈ succs f l := by
  obtain ⟨b, hb, e, he, rfl⟩ := h
  simp only [succs, hb, Option.map_some, Option.getD_some]
  exact List.mem_map_of_mem he

theorem reach_path {r : List Label} (he : f.entry ∈ r) (hc : ∀ l ∈ r, ∀ l' ∈ succs f l, l' ∈ r) :
    ∀ {ls l}, Path f f.entry ls l → l ∈ r ∧ ∀ x ∈ ls, x ∈ r := by
  intro ls l h
  induction h with
  | refl => exact ⟨he, by simp [he]⟩
  | step _ hs ih =>
    have := hc _ ih.1 _ (mem_succs hs)
    exact ⟨this, by simpa [this] using ih.2⟩

theorem dom_path {r : List Label} {D : Doms} (he : f.entry ∈ r) (hc : ∀ l ∈ r, ∀ l' ∈ succs f l, l' ∈ r)
    (hde : ∀ d ∈ D.get f.entry, d = f.entry)
    (hdp : ∀ b ∈ r, ∀ p ∈ preds f r b, ∀ d ∈ D.get b, d = b ∨ d ∈ D.get p) :
    ∀ {ls l}, Path f f.entry ls l → ∀ d ∈ D.get l, d ∈ ls := by
  intro ls l h
  induction h with
  | refl => intro d hd; rw [hde d hd]; exact List.mem_singleton_self _
  | @step ls l l' hp hs ih =>
    intro d hd
    have hl := (reach_path he hc hp).1
    have hl' := hc _ hl _ (mem_succs hs)
    have hpr : l ∈ preds f r l' := List.mem_filter.2 ⟨hl, by simpa using mem_succs hs⟩
    rcases hdp l' hl' l hpr d hd with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih d h)

theorem mem_defSites {x : ATemp} {l : Label} {pos : Option Nat} (h : DefAt f x l pos) : (x, l, pos) ∈ defSites f := by
  simp only [defSites, List.mem_flatMap, List.mem_append, List.mem_map]
  cases pos with
  | none =>
    obtain ⟨b, hb, hx⟩ := h
    exact ⟨(l, b), Func.block_mem hb, .inl ⟨x, hx, rfl⟩⟩
  | some i =>
    obtain ⟨b, hb, ins, hi, hx⟩ := h
    exact ⟨(l, b), Func.block_mem hb, .inr ⟨(ins, i), List.mk_mem_zipIdx_iff_getElem?.2 hi, x, hx, rfl⟩⟩

theorem defAt_of_mem (hl : (f.blocks.map (·.1)).Nodup) {x : ATemp} {l : Label} {pos : Option Nat}
    (h : (x, l, pos) ∈ defSites f) : DefAt f x l pos := by
  simp only [defSites, List.mem_flatMap, List.mem_append, List.mem_map] at h
  obtain ⟨⟨l', b⟩, hb, h⟩ := h
  have hb' := Func.block_of_mem hl hb
  rcases h with ⟨y, hy, e⟩ | ⟨⟨ins, i⟩, hi, y, hy, e⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨b, hb', hy⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨b, hb', ins, List.mk_mem_zipIdx_iff_getElem?.1 hi, hy⟩

theorem eq_of_nodup_fst {α β : Type} : ∀ {L : List (α × β)}, (L.map (·.1)).Nodup → ∀ {a b : α × β},
    a ∈ L → b ∈ L → a.1 = b.1 → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: L, hn, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h₁ | h₁ <;> rcases List.mem_cons.1 hb with h₂ | h₂
    · rw [h₁, h₂]
    · subst h₁; exact absurd (e ▸ List.mem_map_of_mem h₂) hn.1
    · subst h₂; exact absurd (e.symm ▸ List.mem_map_of_mem h₁) hn.1
    · exact eq_of_nodup_fst hn.2 h₁ h₂ e

theorem params_sub {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) :
    List.Sublist (b.params.map fun x => (x, l, (none : Option Nat))) (defSites f) := by
  unfold defSites
  rw [List.flatMap_def]
  exact (List.sublist_append_left _ _).trans (List.sublist_flatten_of_mem (List.mem_map.2 ⟨(l, b), hb, rfl⟩))

/-- **The checker is sound.** -/
theorem check_sound (h : check f = true) : Cfg.Ssa f := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hok, hnd⟩, he⟩, hc⟩, hde⟩, hdp⟩, huse⟩ := h
  have hf := (checkFunc_iff f).1 hok
  have hdef : ∀ {x l pos l' pos'}, DefAt f x l pos → DefAt f x l' pos' → l = l' ∧ pos = pos' := by
    intro x l pos l' pos' h₁ h₂
    have := eq_of_nodup_fst hnd (mem_defSites h₁) (mem_defSites h₂) rfl
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨hf, ?_, fun x l pos l' pos' h₁ h₂ => hdef h₁ h₂, ?_⟩
  · intro l b hb
    have := (hnd.sublist ((params_sub (Func.block_mem hb)).map (·.1)))
    simpa [List.map_map, Function.comp_def] using this
  · intro x l i l' pos hr hu hd
    obtain ⟨ls, hp⟩ := hr
    have hlr := (reach_path he hc hp).1
    obtain ⟨b, hb, hu⟩ := hu
    have hu' := huse (l, b) (Func.block_mem hb)
    rcases hu' with hn | hu'
    · have : (reach f).contains l = true := by simpa using hlr
      rw [this] at hn; cases hn
    have hok' : useOk f (doms f (reach f)) l i x = true := by
      rcases hu with ⟨ins, hi, hx⟩ | ⟨rfl, hx⟩
      · exact hu'.1 (ins, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi) x hx
      · exact hu'.2 x hx
    unfold useOk at hok'
    cases hfd : (defSites f).find? (·.1 == x) with
    | none =>
      have := List.find?_eq_none.1 hfd _ (mem_defSites hd)
      simp at this
    | some s =>
      obtain ⟨y, l'', pos'⟩ := s
      have hm := List.mem_of_find?_eq_some hfd
      have hy : y = x := by simpa using List.find?_some hfd
      subst hy
      obtain ⟨rfl, rfl⟩ := hdef (defAt_of_mem hf.labels hm) hd
      rw [hfd] at hok'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem] at hok'
      rcases hok' with ⟨rfl, hbf⟩ | ⟨hne, hm'⟩
      · refine .inl ⟨rfl, ?_⟩
        cases pos' with
        | none => trivial
        | some j => exact (by simpa [beforeB] using hbf : j < i)
      · exact .inr ⟨hne, fun ls hp => dom_path he hc hde hdp hp _ hm'⟩

end

/-- The unit checker is sound. -/
theorem checkUnit_sound {g : Unit} (h : checkUnit g = true) : g.Ssa :=
  fun f hf => check_sound (List.all_eq_true.1 h f hf)

end Ssa

end VerifiedCC.IR.Cfg
