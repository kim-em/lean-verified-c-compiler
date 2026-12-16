/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Live
import VerifiedCC.Backend.X64.Mx.Rename
import VerifiedCC.IR.Live
import Std.Data.HashMap.Lemmas

/-!
# The register allocator: interference, colouring, renaming

docs/design/SSA.md, section 5 (the milestone-7 design, PR #152; this
docstring is self-contained). Per function:

1. liveness of the virtual registers (`Mx.liveIn`, a post-fixpoint);
2. the pairs that must get different colours (`funcPairs`): a register
   an instruction defines and each register live after it, or defined
   with it (Chaitin's rule, except a 64-bit copy's two sides); a block's
   parameters and each other parameter or register live at the start of
   its body; the function's parameters pairwise;
3. greedy colouring (`colourAll`) in the order of the function's
   registers, each register taking a colour none of its coloured
   neighbours has, preferring the colour of a copy-related register (the
   other side of a 64-bit copy, an edge's argument and its parameter):
   the coalescing. It makes such a copy a move of a register to itself,
   *eligible* for removal; this pass removes nothing (the move stays, and
   emission still performs it, through the edge buffer for an edge),
   and destruction (PR 4 of the design) drops them;
4. the renaming of every register to its colour (`func`).

Correctness needs only that the colouring separates every pair
(`respects`): greedy colouring does, in any order, because each register
avoids its already-coloured neighbours and the adjacency is symmetric.
The order and the preferences only decide how many colours are used and
which copies disappear. `Proof/Alloc/` proves that the renaming by a
colouring with `Respects` refines the input (`Alloc.correct`).

The pass is not yet in `compileUnit`: wiring it in (before emission,
which then places colour `k` in spill slot `k` with `spillAll`, an
injective assignment, `Assignment.Valid` as it stands) is the next step
of SSA.md section 10, with the composition lemmas generalised from the
selected units to the allocated ones.
-/

namespace VerifiedCC.Backend.X64.Regalloc

open VerifiedCC.IR VerifiedCC.Backend.X64.Mx

/-! ### The pairs that must differ -/

/-- The pairs an instruction contributes, with `after` live after it: each
register it defines, against each register live after it or defined
with it, other than itself and other than a 64-bit copy's source. -/
def instrPairs (i : Mx.Instr) (after : List VReg) : List (VReg × VReg) :=
  i.defs.flatMap fun d => (after ++ i.defs).filterMap fun v =>
    if v = d ∨ i.copy = some (d, v) then none else some (d, v)

/-- The registers live before `is` (then `t`), with the pairs of the
instructions of `is`, in one backward pass. -/
def bodyScan (bk : Mx.Blocks) (L : IR.Label → List VReg) (t : Term) (is : List Mx.Instr) :
    List VReg × List (VReg × VReg) :=
  -- A backward fold, as `liveBeforeIn`: no stack per instruction.
  is.foldr (fun i r => (insAll i.uses (r.1.filter (· ∉ i.defs)), instrPairs i r.1 ++ r.2)) (liveOutIn bk L t, [])

theorem bodyScan_cons {bk : Mx.Blocks} {L : IR.Label → List VReg} {t : Term} {i : Mx.Instr} {is : List Mx.Instr} :
    bodyScan bk L t (i :: is) =
      (insAll i.uses ((bodyScan bk L t is).1.filter (· ∉ i.defs)),
        instrPairs i (bodyScan bk L t is).1 ++ (bodyScan bk L t is).2) := rfl

theorem bodyScan_fst (bk : Mx.Blocks) (L : IR.Label → List VReg) (t : Term) :
    ∀ is, (bodyScan bk L t is).1 = liveBeforeIn bk L is t
  | [] => rfl
  | i :: is => by
    rw [bodyScan_cons, bodyScan_fst bk L t is]; rfl

/-- Each element of `ps` against each other element of `ps ++ qs`. -/
def against (ps qs : List VReg) : List (VReg × VReg) :=
  ps.flatMap fun p => (ps ++ qs).filterMap fun v => if v = p then none else some (p, v)

/-- A block's pairs: its parameters, and its body's. -/
def blockPairs (bk : Mx.Blocks) (L : IR.Label → List VReg) (lb : IR.Label × Block) : List (VReg × VReg) :=
  against lb.2.params (L lb.1) ++ (bodyScan bk L lb.2.term lb.2.body).2

/-- A function's pairs, its blocks looked up by `bk`. -/
def funcPairs (f : Func) (bk : Mx.Blocks) (L : IR.Label → List VReg) : List (VReg × VReg) :=
  against (f.params.map (·.2)) [] ++ f.blocks.flatMap (blockPairs bk L)

/-! ### Adjacency -/

/-- Add an edge in both directions. -/
def addEdge (m : Std.HashMap Nat (List VReg)) (a b : VReg) : Std.HashMap Nat (List VReg) :=
  let m := m.insert a.id (b :: m.getD a.id [])
  m.insert b.id (a :: m.getD b.id [])

/-- The adjacency of a list of pairs, by register identifier. -/
def adjOf (ps : List (VReg × VReg)) : Std.HashMap Nat (List VReg) :=
  ps.foldl (fun m p => addEdge m p.1 p.2) {}

/-- The neighbours of `v`. -/
def nbrs (adj : Std.HashMap Nat (List VReg)) (v : VReg) : List VReg := adj.getD v.id []

theorem VReg.eq_of_id {a b : VReg} (h : a.id = b.id) : a = b := by cases a; cases b; simp_all

theorem mem_nbrs_addEdge {m : Std.HashMap Nat (List VReg)} {a b v w : VReg} :
    w ∈ nbrs (addEdge m a b) v ↔ (v.id = a.id ∧ w = b) ∨ (v.id = b.id ∧ w = a) ∨ w ∈ nbrs m v := by
  unfold nbrs addEdge
  simp only [Std.HashMap.getD_insert, beq_iff_eq]
  by_cases h1 : b.id = v.id <;> by_cases h2 : a.id = v.id <;>
    simp only [h1, h2, ↓reduceIte, List.mem_cons]
  all_goals (constructor <;> intro h <;> (repeat' rcases h with h | h) <;> simp_all [eq_comm])

theorem nbrs_addEdge_mono {m : Std.HashMap Nat (List VReg)} {a b v w : VReg} (h : w ∈ nbrs m v) :
    w ∈ nbrs (addEdge m a b) v := mem_nbrs_addEdge.mpr (Or.inr (Or.inr h))

/-- Adjacency is symmetric (`Symm m`), and `addEdge` keeps it so. -/
def Symm (m : Std.HashMap Nat (List VReg)) : Prop := ∀ a b, b ∈ nbrs m a → a ∈ nbrs m b

theorem symm_addEdge {m : Std.HashMap Nat (List VReg)} (hs : Symm m) (a b : VReg) : Symm (addEdge m a b) := by
  intro x y hxy
  rcases mem_nbrs_addEdge.mp hxy with ⟨h, rfl⟩ | ⟨h, rfl⟩ | h
  · exact mem_nbrs_addEdge.mpr (Or.inr (Or.inl ⟨rfl, VReg.eq_of_id h⟩))
  · exact mem_nbrs_addEdge.mpr (Or.inl ⟨rfl, VReg.eq_of_id h⟩)
  · exact nbrs_addEdge_mono (hs x y h)

theorem adjOf_foldl {ps : List (VReg × VReg)} {m : Std.HashMap Nat (List VReg)} :
    (Symm m → Symm (ps.foldl (fun m p => addEdge m p.1 p.2) m)) ∧
    (∀ v w, w ∈ nbrs m v → w ∈ nbrs (ps.foldl (fun m p => addEdge m p.1 p.2) m) v) ∧
    (∀ p ∈ ps, p.2 ∈ nbrs (ps.foldl (fun m p => addEdge m p.1 p.2) m) p.1) := by
  induction ps generalizing m with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨fun hs => ih.1 (symm_addEdge hs _ _), fun v w h => ih.2.1 v w (nbrs_addEdge_mono h), ?_⟩
    rintro p (rfl | hp)
    · exact ih.2.1 _ _ (mem_nbrs_addEdge.mpr (Or.inl ⟨rfl, rfl⟩))
    · exact ih.2.2 p hp

theorem adjOf_symm (ps : List (VReg × VReg)) : Symm (adjOf ps) :=
  adjOf_foldl.1 fun a b h => by simp [nbrs] at h

theorem adjOf_mem {ps : List (VReg × VReg)} {p : VReg × VReg} (h : p ∈ ps) : p.2 ∈ nbrs (adjOf ps) p.1 :=
  adjOf_foldl.2.2 p h

/-! ### Colouring -/

/-- The least colour from `c` not in `ex`, the colours of `ex` also in
the set `s` (membership tests in constant time; the list bounds the
search). -/
def firstFree (ex : List Nat) (s : Std.HashSet Nat) (hs : ∀ c, s.contains c = ex.contains c) (c : Nat) : Nat :=
  if h : s.contains c then firstFree ex s hs (c + 1) else c
termination_by (ex.filter (c ≤ ·)).length
decreasing_by
  exact Live.length_filter_lt_of (fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega)
    (List.elem_iff.mp (hs c ▸ h)) (by simp) (by simp)

theorem firstFree_not_mem (ex : List Nat) (s : Std.HashSet Nat) (hs : ∀ c, s.contains c = ex.contains c) (c : Nat) :
    firstFree ex s hs c ∉ ex := by
  fun_induction firstFree ex s hs c with
  | case1 c h ih => exact ih
  | case2 c h => intro hm; exact h (by rw [hs]; exact List.elem_iff.mpr hm)

/-- The colour of `v`, given the colours so far: the first colour of a
copy-related register that no neighbour has, else the least colour no
neighbour has. -/
def pick (adj pref : Std.HashMap Nat (List VReg)) (col : Std.HashMap Nat Nat) (v : VReg) : Nat :=
  let ex := (nbrs adj v).filterMap fun w => col[w.id]?
  -- The neighbours' colours as a set, built once for the vertex.
  let s := Std.HashSet.ofList ex
  match ((pref.getD v.id []).filterMap fun w => col[w.id]?).find? (fun c => !s.contains c) with
  | some c => c
  | none => firstFree ex s (fun _ => Std.HashSet.contains_ofList) 0

theorem pick_not_mem {adj pref : Std.HashMap Nat (List VReg)} {col : Std.HashMap Nat Nat} {v w : VReg}
    (hw : w ∈ nbrs adj v) {c : Nat} (hc : col[w.id]? = some c) : pick adj pref col v ≠ c := by
  have hex : c ∈ (nbrs adj v).filterMap fun w => col[w.id]? := List.mem_filterMap.mpr ⟨w, hw, hc⟩
  simp only [pick]
  split
  · rename_i c' hf
    have := List.find?_some hf
    intro e; subst e
    simp_all [Std.HashSet.contains_ofList]
  · intro e
    exact firstFree_not_mem _ _ _ 0 (e ▸ hex)

/-- Colour the registers of `order` in turn (a register already coloured
keeps its colour). -/
def cstep (adj pref : Std.HashMap Nat (List VReg)) (col : Std.HashMap Nat Nat) (v : VReg) : Std.HashMap Nat Nat :=
  if col.contains v.id then col else col.insert v.id (pick adj pref col v)

def colourAll (adj pref : Std.HashMap Nat (List VReg)) (order : List VReg) : Std.HashMap Nat Nat :=
  order.foldl (cstep adj pref) {}

/-- A partial colouring separates neighbours. -/
def Proper (adj : Std.HashMap Nat (List VReg)) (col : Std.HashMap Nat Nat) : Prop :=
  ∀ a b, b ∈ nbrs adj a → a.id ≠ b.id → ∀ ca cb, col[a.id]? = some ca → col[b.id]? = some cb → ca ≠ cb

set_option linter.deprecated false in
theorem proper_step {adj pref : Std.HashMap Nat (List VReg)} (hs : Symm adj) {col : Std.HashMap Nat Nat}
    (hp : Proper adj col) (v : VReg) :
    Proper adj (cstep adj pref col v) := by
  unfold cstep
  split
  · exact hp
  · rename_i hv
    intro a b hab hne ca cb ha hb
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at ha hb
    by_cases h1 : v.id = a.id <;> by_cases h2 : v.id = b.id
    · exact absurd (h1.symm.trans h2) hne
    · rw [if_pos h1] at ha; rw [if_neg h2] at hb
      cases ha
      exact pick_not_mem (by rw [VReg.eq_of_id h1]; exact hab) hb
    · rw [if_neg h1] at ha; rw [if_pos h2] at hb
      cases hb
      exact fun e => pick_not_mem (by rw [VReg.eq_of_id h2]; exact hs a b hab) ha e.symm
    · rw [if_neg h1] at ha; rw [if_neg h2] at hb
      exact hp a b hab hne ca cb ha hb

theorem colourAll_foldl {adj pref : Std.HashMap Nat (List VReg)} (hs : Symm adj) :
    ∀ (order : List VReg) (col : Std.HashMap Nat Nat), Proper adj col →
      Proper adj (order.foldl (cstep adj pref) col) ∧
        (∀ v : VReg, col.contains v.id = true → (order.foldl (cstep adj pref) col).contains v.id = true) ∧
        ∀ v ∈ order, (order.foldl (cstep adj pref) col).contains v.id = true
  | [], col, hp => by simp [hp]
  | v :: vs, col, hp => by
    simp only [List.foldl_cons, List.mem_cons]
    have ih := colourAll_foldl (pref := pref) hs vs _ (proper_step (pref := pref) hs hp v)
    refine ⟨ih.1, fun w hw => ih.2.1 w ?_, ?_⟩
    · unfold cstep; split
      · exact hw
      · simp [Std.HashMap.contains_insert, hw]
    · rintro w (rfl | hw)
      · apply ih.2.1
        unfold cstep; split
        · assumption
        · simp [Std.HashMap.contains_insert]
      · exact ih.2.2 w hw

theorem colourAll_proper {adj pref : Std.HashMap Nat (List VReg)} (hs : Symm adj) (order : List VReg) :
    Proper adj (colourAll adj pref order) ∧ ∀ v ∈ order, (colourAll adj pref order).contains v.id = true := by
  have := colourAll_foldl (pref := pref) hs order {} (fun a b _ _ ca cb ha _ => by simp at ha)
  exact ⟨this.1, this.2.2⟩

/-! ### The allocator -/

/-- Copy-related registers: the two sides of a 64-bit copy, an edge's
argument and the parameter it is passed to. -/
def prefOf (f : Func) (bk : Mx.Blocks) : Std.HashMap Nat (List VReg) :=
  let rel : List (VReg × VReg) := f.blocks.flatMap fun lb =>
    lb.2.body.filterMap Mx.Instr.copy ++ lb.2.term.edges.flatMap fun e => (paramsIn bk e.target).zip e.args
  rel.foldl (fun m p => addEdge m p.1 p.2) {}

/-- The colouring order: the function's registers, in order, and every
register of a pair (all of them registers of the function, but the
colouring does not need to know that). -/
def order (f : Func) (ps : List (VReg × VReg)) : List VReg := f.vregs ++ ps.flatMap fun p => [p.1, p.2]

/-- The colouring: each register's id to its colour. -/
def colouring (f : Func) : Std.HashMap Nat Nat :=
  -- Solve once: `liveIn f` would solve again at every lookup.
  let sol := liveSol f
  -- Look blocks up in an index: `Func.block` scans the block list.
  let ix := f.index
  let bk : Mx.Blocks := fun l => ix[l]?
  let ps := funcPairs f bk fun l => sol.get l
  colourAll (adjOf ps) (prefOf f bk) (order f ps)

/-- The colour of every register: register `v` becomes register `σ v`. -/
def colour (f : Func) : VReg → VReg := fun v => ⟨(colouring f).getD v.id 0⟩

/-- **The allocator** for one function: its renaming by the colouring.
(The colouring is computed once, here: the compiled `colour f v` takes
both arguments at once, so `f.rename (colour f)` would colour the
function again at every register.) -/
def func (f : Func) : Func :=
  let c := colouring f
  f.rename fun v => ⟨c.getD v.id 0⟩

theorem func_eq (f : Func) : func f = f.rename (colour f) := rfl

/-- The allocator for a unit. -/
def unit (m : Mx.Unit) : Mx.Unit := { m with funcs := m.funcs.map func }

/-! ### The colouring separates every pair -/

/-- What the renaming's proof needs of `σ` (docs/design/SSA.md, 5.5): a
definition differs from what is live after it and from what the same
instruction defines (except a 64-bit copy's source), a block parameter
from the other parameters and from what is live at the start of the
block's body, a function parameter from the other parameters. -/
structure Respects (f : Func) (L : IR.Label → List VReg) (σ : VReg → VReg) : Prop where
  defs : ∀ l b, f.block l = some b → ∀ pre i post, b.body = pre ++ i :: post →
    ∀ d ∈ i.defs, ∀ v, (v ∈ liveBefore f L post b.term ∨ v ∈ i.defs) → v ≠ d → i.copy ≠ some (d, v) →
      σ d ≠ σ v
  params : ∀ l b, f.block l = some b → ∀ p ∈ b.params, ∀ v ∈ b.params ++ L l, v ≠ p → σ p ≠ σ v
  fparams : ∀ p ∈ f.params.map (·.2), ∀ v ∈ f.params.map (·.2), v ≠ p → σ p ≠ σ v

theorem mem_against {ps qs : List VReg} {p v : VReg} (hp : p ∈ ps) (hv : v ∈ ps ++ qs) (hne : v ≠ p) :
    (p, v) ∈ against ps qs := by
  unfold against
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨v, hv, by simp [hne]⟩⟩

theorem mem_bodyScan {f : Func} {L : IR.Label → List VReg} {t : Term} {i : Mx.Instr} {post : List Mx.Instr}
    {q : VReg × VReg} (hq : q ∈ instrPairs i (liveBefore f L post t)) :
    ∀ pre, q ∈ (bodyScan f.block L t (pre ++ i :: post)).2
  | [] => by
    rw [List.nil_append, bodyScan_cons, bodyScan_fst]
    exact List.mem_append_left _ hq
  | j :: pre => by
    rw [List.cons_append, bodyScan_cons]
    exact List.mem_append_right _ (mem_bodyScan hq pre)

theorem colour_eq (f : Func) : colour f = fun v =>
    ⟨(colourAll (adjOf (funcPairs f f.block (liveIn f))) (prefOf f f.block)
      (order f (funcPairs f f.block (liveIn f)))).getD v.id 0⟩ := by
  show (fun v : VReg => (⟨(colourAll (adjOf (funcPairs f (fun l => f.index[l]?) (liveIn f))) (prefOf f (fun l => f.index[l]?))
      (order f (funcPairs f (fun l => f.index[l]?) (liveIn f)))).getD v.id 0⟩ : VReg)) = _
  rw [f.index_lookup]

theorem colour_sep {f : Func} {p : VReg × VReg} (hp : p ∈ funcPairs f f.block (liveIn f)) (hne : p.2 ≠ p.1) :
    colour f p.1 ≠ colour f p.2 := by
  have hs := adjOf_symm (funcPairs f f.block (liveIn f))
  obtain ⟨hpr, hall⟩ := colourAll_proper (pref := prefOf f f.block) hs (order f (funcPairs f f.block (liveIn f)))
  have hin : ∀ v ∈ [p.1, p.2], v ∈ order f (funcPairs f f.block (liveIn f)) := fun v hv =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩)
  have c1 := hall p.1 (hin _ (by simp))
  have c2 := hall p.2 (hin _ (by simp))
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at c1 c2
  obtain ⟨a, ha⟩ := c1
  obtain ⟨b, hb⟩ := c2
  have hid : p.1.id ≠ p.2.id := fun e => hne (VReg.eq_of_id e).symm
  have := hpr p.1 p.2 (adjOf_mem hp) hid a b ha hb
  rw [colour_eq]
  simp only [Std.HashMap.getD_eq_getD_getElem?, ha, hb, Option.getD_some, ne_eq, VReg.mk.injEq]
  exact this

theorem block_pairs_mem {f : Func} {l : IR.Label} {b : Block} (hb : f.block l = some b) {q : VReg × VReg}
    (hq : q ∈ blockPairs f.block (liveIn f) (l, b)) : q ∈ funcPairs f f.block (liveIn f) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(l, b), Func.block_mem hb, hq⟩)

/-- **The colouring separates every pair** the renaming's proof needs. -/
theorem respects (f : Func) : Respects f (liveIn f) (colour f) where
  defs l b hb pre i post hbody d hd v hv hne hcp := by
    have hq : (d, v) ∈ instrPairs i (liveBefore f (liveIn f) post b.term) := by
      unfold instrPairs
      refine List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨v, ?_, ?_⟩⟩
      · rcases hv with hv | hv
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ hv
      · simp [hne, hcp]
    have := mem_bodyScan hq pre
    rw [← hbody] at this
    exact colour_sep (p := (d, v)) (block_pairs_mem hb (List.mem_append_right _ this)) hne
  params l b hb p hp v hv hne :=
    colour_sep (p := (p, v)) (block_pairs_mem hb (List.mem_append_left _ (mem_against hp hv hne))) hne
  fparams p hp v hv hne :=
    colour_sep (p := (p, v)) (List.mem_append_left _ (mem_against hp (List.mem_append_left _ hv) hne)) hne

end VerifiedCC.Backend.X64.Regalloc
