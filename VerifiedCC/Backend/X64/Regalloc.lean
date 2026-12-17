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

docs/design/SSA.md, section 5 (the milestone-7 design; this docstring
is self-contained). Per function:

1. liveness of the virtual registers (`Mx.liveIn`, a post-fixpoint);
2. the pairs that must get different colours (`funcPairs`): a register
   an instruction defines and each register live after it, or defined
   with it (Chaitin's rule, except a 64-bit copy's two sides); a block's
   parameters and each other parameter or register live at the start of
   its body; the function's parameters pairwise;
3. greedy colouring (`colourAll`) in dominance order (`domOrder`: the
   function's parameters, then the blocks reachable from the entry in
   reverse postorder, each block's parameters and definitions in program
   order), then the function's registers (`f.vregs`) and the adjacency's
   keys (`adjKeys`), which cover what the first list misses, each
   register taking a colour none of its coloured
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
which copies become self-moves, eligible for removal later (destruction,
docs/design/SSA.md section 4); this pass removes none, and emission
executes them. `Proof/Alloc/` proves that the renaming by a
colouring with `Respects` refines the input (`Alloc.correct`).

The pass runs in `compileUnit`, between selection and emission
(`Backend.x64.emit`), which then places the colours with `place`
(`Backend/X64/Place.lean`: the heaviest in the callee-saved registers,
the rest in spill slots), an injective assignment (`place_valid`). `Main.Chain.refines` composes `Alloc.correct` between emission's
and selection's correctness, and the emission-side lemmas are stated for
the allocated units (`Proof/Alloc/Keep.lean`: allocation keeps `Mx.Ok`,
emission's checks and the units' symbols).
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
  is.foldr (fun i r => (insAll i.uses (Mx.dropDefs i.defs r.1), instrPairs i r.1 ++ r.2)) (liveOutIn bk L t, [])

theorem bodyScan_cons {bk : Mx.Blocks} {L : IR.Label → List VReg} {t : Term} {i : Mx.Instr} {is : List Mx.Instr} :
    bodyScan bk L t (i :: is) =
      (insAll i.uses (Mx.dropDefs i.defs (bodyScan bk L t is).1),
        instrPairs i (bodyScan bk L t is).1 ++ (bodyScan bk L t is).2) := rfl

theorem bodyScan_fst (bk : Mx.Blocks) (L : IR.Label → List VReg) (t : Term) :
    ∀ is, (bodyScan bk L t is).1 = liveBeforeIn bk L is t
  | [] => rfl
  | i :: is => by
    rw [bodyScan_cons, bodyScan_fst bk L t is, liveBeforeIn_eq, liveBeforeIn_eq]; rfl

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

/-! ### The interference graph, built without repetitions

The pairs (`funcPairs`) are the specification; the allocator does not
materialise them. It folds each instruction's pairs into the graph as
the backward scan produces them (`scanIG`, `funcIG`), and adds an edge
only the first time its two registers meet (`IG.seen`): a scratch
register redefined `N` times while `K` registers stay live gives `K`
edges, not `N × K` pairs. The colouring order is the dominance order
(`domOrder`), then the function's registers, then the keys of the
adjacency (`adjKeys`), which cover every register with an edge
(`mem_adjKeys`) without listing each once per edge. -/

/-- The graph under construction. -/
structure IG where
  adj : Std.HashMap Nat (List VReg) := {}
  seen : Std.HashSet (Nat × Nat) := {}

/-- The key of an unordered pair of registers. -/
def key (a b : VReg) : Nat × Nat := if a.id ≤ b.id then (a.id, b.id) else (b.id, a.id)

theorem key_comm (a b : VReg) : key a b = key b a := by
  unfold key; by_cases h : a.id ≤ b.id <;> by_cases h' : b.id ≤ a.id <;> simp [h, h'] <;> omega

theorem key_eq {a b c d : VReg} (h : key a b = key c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold key at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;>
    first
    | exact .inl ⟨VReg.eq_of_id h.1, VReg.eq_of_id h.2⟩
    | exact .inr ⟨VReg.eq_of_id h.1, VReg.eq_of_id h.2⟩
    | exact .inr ⟨VReg.eq_of_id h.2, VReg.eq_of_id h.1⟩
    | exact .inl ⟨VReg.eq_of_id h.2, VReg.eq_of_id h.1⟩

/-- Add the edge `a`–`b`, unless it is there. -/
def IG.add (g : IG) (a b : VReg) : IG :=
  if g.seen.contains (key a b) then g
  else { adj := addEdge g.adj a b, seen := g.seen.insert (key a b) }

/-- What the construction keeps: the adjacency is symmetric and a seen
pair is an edge. -/
structure IG.Inv (g : IG) : Prop where
  symm : Symm g.adj
  seen : ∀ a b, g.seen.contains (key a b) = true → b ∈ nbrs g.adj a

theorem IG.inv_empty : IG.Inv {} where
  symm a b h := by simp [nbrs] at h
  seen a b h := by simp at h

theorem IG.add_mono {g : IG} {a b v w : VReg} (h : w ∈ nbrs g.adj v) : w ∈ nbrs (g.add a b).adj v := by
  unfold IG.add; split
  · exact h
  · exact nbrs_addEdge_mono h

theorem IG.add_inv {g : IG} (hg : g.Inv) (a b : VReg) : (g.add a b).Inv := by
  unfold IG.add; split
  · exact hg
  · refine ⟨symm_addEdge hg.symm a b, fun x y hxy => ?_⟩
    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hxy
      rcases hxy with e | e
      · rcases key_eq e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_nbrs_addEdge.mpr (.inl ⟨rfl, rfl⟩)
        · exact mem_nbrs_addEdge.mpr (.inr (.inl ⟨rfl, rfl⟩))
      · exact nbrs_addEdge_mono (hg.seen x y e)

theorem IG.add_mem {g : IG} (hg : g.Inv) (a b : VReg) : b ∈ nbrs (g.add a b).adj a := by
  unfold IG.add; split
  · rename_i h; exact hg.seen a b h
  · exact mem_nbrs_addEdge.mpr (.inl ⟨rfl, rfl⟩)

/-- Add every pair of `ps`. -/
def IG.addAll (g : IG) (ps : List (VReg × VReg)) : IG := ps.foldl (fun g p => g.add p.1 p.2) g

theorem IG.addAll_spec : ∀ (ps : List (VReg × VReg)) {g : IG}, g.Inv →
    (g.addAll ps).Inv ∧ (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (g.addAll ps).adj v) ∧
      ∀ p ∈ ps, p.2 ∈ nbrs (g.addAll ps).adj p.1
  | [], _, hg => ⟨hg, fun _ _ h => h, by simp⟩
  | q :: qs, g, hg => by
    have ih := IG.addAll_spec qs (IG.add_inv hg q.1 q.2)
    refine ⟨ih.1, fun v w h => ih.2.1 v w (IG.add_mono h), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ih.2.1 _ _ (IG.add_mem hg _ _)
    · exact ih.2.2 p hp

/-- The backward scan of `is` (then `t`), folding each instruction's
pairs into `g`: what is live before `is` (a live set with its
membership index, `Mx.LS`), and the graph. -/
def scanIG (bk : Mx.Blocks) (L : IR.Label → List VReg) (t : Term) (is : List Mx.Instr) (g : IG) : Mx.LS × IG :=
  is.foldr (fun i r => (Mx.LS.step i r.1, r.2.addAll (instrPairs i r.1.1))) (Mx.LS.ofList (liveOutIn bk L t), g)

theorem scanIG_cons {bk : Mx.Blocks} {L : IR.Label → List VReg} {t : Term} {i : Mx.Instr} {is : List Mx.Instr}
    {g : IG} : scanIG bk L t (i :: is) g =
      (Mx.LS.step i (scanIG bk L t is g).1,
        (scanIG bk L t is g).2.addAll (instrPairs i (scanIG bk L t is g).1.1)) := rfl

theorem scanIG_spec (bk : Mx.Blocks) (L : IR.Label → List VReg) (t : Term) :
    ∀ (is : List Mx.Instr) {g : IG}, g.Inv →
      (scanIG bk L t is g).1.1 = (bodyScan bk L t is).1 ∧ (scanIG bk L t is g).1.Good ∧ (scanIG bk L t is g).2.Inv ∧
        (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (scanIG bk L t is g).2.adj v) ∧
        ∀ p ∈ (bodyScan bk L t is).2, p.2 ∈ nbrs (scanIG bk L t is g).2.adj p.1
  | [], _, hg => ⟨rfl, Mx.LS.good_ofList _, hg, fun _ _ h => h, by simp [bodyScan]⟩
  | i :: is, g, hg => by
    obtain ⟨h1, hgood, h2, h3, h4⟩ := scanIG_spec bk L t is hg
    have ha := IG.addAll_spec (instrPairs i (scanIG bk L t is g).1.1) h2
    have hs := Mx.LS.step_spec (i := i) hgood
    rw [scanIG_cons, bodyScan_cons]
    refine ⟨by rw [hs.1, h1], hs.2, ha.1, fun v w h => ha.2.1 v w (h3 v w h), ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [← h1] at hp; exact ha.2.2 p hp
    · exact ha.2.1 _ _ (h4 p hp)

/-- A block's part of the graph: its parameters' pairs, then its body's. -/
def blockIG (bk : Mx.Blocks) (L : IR.Label → List VReg) (g : IG) (lb : IR.Label × Block) : IG :=
  (scanIG bk L lb.2.term lb.2.body (g.addAll (against lb.2.params (L lb.1)))).2

theorem blockIG_spec (bk : Mx.Blocks) (L : IR.Label → List VReg) (lb : IR.Label × Block) {g : IG} (hg : g.Inv) :
    (blockIG bk L g lb).Inv ∧ (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (blockIG bk L g lb).adj v) ∧
      ∀ p ∈ blockPairs bk L lb, p.2 ∈ nbrs (blockIG bk L g lb).adj p.1 := by
  have ha := IG.addAll_spec (against lb.2.params (L lb.1)) hg
  obtain ⟨_, _, h2, h3, h4⟩ := scanIG_spec bk L lb.2.term lb.2.body ha.1
  refine ⟨h2, fun v w h => h3 v w (ha.2.1 v w h), fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h3 _ _ (ha.2.2 p hp)
  · exact h4 p hp

theorem blocksIG_spec (bk : Mx.Blocks) (L : IR.Label → List VReg) :
    ∀ (bs : List (IR.Label × Block)) {g : IG}, g.Inv →
      (bs.foldl (blockIG bk L) g).Inv ∧ (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (bs.foldl (blockIG bk L) g).adj v) ∧
        ∀ p ∈ bs.flatMap (blockPairs bk L), p.2 ∈ nbrs (bs.foldl (blockIG bk L) g).adj p.1
  | [], _, hg => ⟨hg, fun _ _ h => h, by simp⟩
  | lb :: bs, g, hg => by
    have hb := blockIG_spec bk L lb hg
    have ih := blocksIG_spec bk L bs hb.1
    refine ⟨ih.1, fun v w h => ih.2.1 v w (hb.2.1 v w h), fun p hp => ?_⟩
    rw [List.flatMap_cons] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih.2.1 _ _ (hb.2.2 p hp)
    · exact ih.2.2 p hp

/-- The function's graph: the parameters' pairs, then each block's. -/
def funcIG (f : Func) (bk : Mx.Blocks) (L : IR.Label → List VReg) : IG :=
  f.blocks.foldl (blockIG bk L) (({} : IG).addAll (against (f.params.map (·.2)) []))

theorem funcIG_spec (f : Func) (bk : Mx.Blocks) (L : IR.Label → List VReg) :
    (funcIG f bk L).Inv ∧ ∀ p ∈ funcPairs f bk L, p.2 ∈ nbrs (funcIG f bk L).adj p.1 := by
  have ha := IG.addAll_spec (against (f.params.map (·.2)) []) IG.inv_empty
  have hb := blocksIG_spec bk L f.blocks ha.1
  refine ⟨hb.1, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hb.2.1 _ _ (ha.2.2 p hp)
  · exact hb.2.2 p hp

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


/-- The registers with an entry in an adjacency. -/
def adjKeys (adj : Std.HashMap Nat (List VReg)) : List VReg := adj.keys.map VReg.mk

/-- A register with a neighbour has an entry. -/
theorem mem_adjKeys {adj : Std.HashMap Nat (List VReg)} {a b : VReg} (h : b ∈ nbrs adj a) :
    a ∈ adjKeys adj := by
  unfold adjKeys
  refine List.mem_map.mpr ⟨a.id, Std.HashMap.mem_keys.mpr ?_, rfl⟩
  apply Classical.byContradiction
  intro hn
  unfold nbrs at h
  rw [Std.HashMap.getD_eq_fallback hn] at h
  simp at h

/-- The registers in **dominance order**: the function's parameters, then
each block reachable from the entry in reverse postorder of a
depth-first walk from the entry (`Mx.postGo`, which lists the blocks
left last first), its parameters and then its instructions' definitions
in program order. A block's dominators come before it in any reverse
postorder of a walk from the entry (a dominator is an ancestor in the
walk's tree), so in strict SSA every register's definition comes after
the definitions that dominate it. For strict SSA code whose blocks are
all reachable, the interference graph is then chordal and this order
colours it with the fewest colours (docs/design/SSA.md, 5.2; Rastello
and Bouchez Tichadou, *Register allocation*). `funcIG` builds the graph
from every block, so code in unreachable blocks, or code not in strict
SSA, carries no such guarantee: there the order is only a heuristic. The order is not
part of correctness (`respects` holds for any order); the registers it
misses (unreachable blocks, registers without a definition) are
coloured after it. -/
def domOrder (f : Func) (ix : Std.HashMap IR.Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) : List VReg :=
  let rpo := postGo ix (f.blocks.map (·.1)) hall {} [.enter f.entry] []
  f.params.map (·.2) ++ rpo.flatMap fun l =>
    match ix[l]? with
    | some b => b.params ++ b.body.flatMap (·.defs)
    | none => []

/-- The colouring: each register's id to its colour. -/
def colouring (f : Func) : Std.HashMap Nat Nat :=
  -- Solve once: `liveIn f` would solve again at every lookup.
  let sol := liveSol f
  -- Look blocks up in an index: `Func.block` scans the block list.
  let ix := f.index
  let bk : Mx.Blocks := fun l => ix[l]?
  let g := funcIG f bk fun l => sol.get l
  colourAll g.adj (prefOf f bk) ((domOrder f ix f.index_mem ++ f.vregs) ++ adjKeys g.adj)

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
    ⟨(colourAll (funcIG f f.block (liveIn f)).adj (prefOf f f.block)
      ((domOrder f f.index f.index_mem ++ f.vregs) ++ adjKeys (funcIG f f.block (liveIn f)).adj)).getD v.id 0⟩ := by
  show (fun v : VReg => (⟨(colourAll (funcIG f (fun l => f.index[l]?) (liveIn f)).adj (prefOf f (fun l => f.index[l]?))
      ((domOrder f f.index f.index_mem ++ f.vregs) ++ adjKeys (funcIG f (fun l => f.index[l]?) (liveIn f)).adj)).getD v.id 0⟩ :
      VReg)) = _
  rw [f.index_lookup]

theorem colour_sep {f : Func} {p : VReg × VReg} (hp : p ∈ funcPairs f f.block (liveIn f)) (hne : p.2 ≠ p.1) :
    colour f p.1 ≠ colour f p.2 := by
  obtain ⟨hinv, hmem⟩ := funcIG_spec f f.block (liveIn f)
  have hadj := hmem p hp
  obtain ⟨hpr, hall⟩ := colourAll_proper (pref := prefOf f f.block) hinv.symm
    ((domOrder f f.index f.index_mem ++ f.vregs) ++ adjKeys (funcIG f f.block (liveIn f)).adj)
  have c1 := hall p.1 (List.mem_append_right _ (mem_adjKeys hadj))
  have c2 := hall p.2 (List.mem_append_right _ (mem_adjKeys (hinv.symm _ _ hadj)))
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at c1 c2
  obtain ⟨a, ha⟩ := c1
  obtain ⟨b, hb⟩ := c2
  have hid : p.1.id ≠ p.2.id := fun e => hne (VReg.eq_of_id e).symm
  have := hpr p.1 p.2 hadj hid a b ha hb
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
