/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Mach.Live
import Std.Data.HashMap.Lemmas

/-!
# The register allocator over a machine language

docs/design/SSA.md, section 5, over any machine language `L`
(docs/design/AARCH64.md, R5-ii). Per function:

1. liveness of the virtual registers (`liveIn`, a post-fixpoint);
2. the pairs that must get different colours (`funcPairs`): a register
   an instruction defines and each register live after it, or defined
   with it (Chaitin's rule, except a copy's two sides, `Lang.copy`); a
   block's parameters and each other parameter or register live at the
   start of its body; the function's parameters pairwise;
3. greedy colouring (`colourAll`) in dominance order (`domOrder`: the
   function's parameters, then the blocks reachable from the entry in
   reverse postorder, each block's parameters and definitions in program
   order), then the function's registers (`Lang.funcVregs`) and the
   adjacency's keys (`adjKeys`), which cover what the first list misses,
   each register taking a colour none of its coloured neighbours has,
   preferring the colour of a copy-related register (the other side of a
   copy, an edge's argument and its parameter): the coalescing. It makes
   such a copy a move of a register to itself, *eligible* for removal;
   this pass removes nothing, and destruction drops them;
4. the renaming of every register to its colour (`func`), a register
   made from its colour by `Lang.ofId`.

Correctness needs only that the colouring separates every pair
(`respects`): greedy colouring does, in any order that includes both
ends of every interference (this one ends with the adjacency's keys,
`adjKeys`), because each register avoids its already-coloured neighbours
and the adjacency is symmetric.
The order and the preferences only decide how many colours are used and
which copies become self-moves. x86-64's allocator
(`Backend/X64/Regalloc.lean`) is this one at `Mx.lang`.
-/

namespace VerifiedCC.Backend.Mach.Regalloc

open VerifiedCC.IR VerifiedCC.Backend.Mach

variable {L : Lang}

/-! ### The pairs that must differ -/

/-- The pairs an instruction contributes, with `after` live after it: each
register it defines, against each register live after it or defined
with it, other than itself and other than a copy's source (`Lang.copy`). -/
def instrPairs (i : L.Instr) (after : List L.Reg) : List (L.Reg × L.Reg) :=
  (L.defs i).flatMap fun d => (after ++ (L.defs i)).filterMap fun v =>
    if v = d ∨ (L.copy i) = some (d, v) then none else some (d, v)

/-- The registers live before `is` (then `t`), with the pairs of the
instructions of `is`, in one backward pass. -/
def bodyScan (bk : Blocks L) (Lv : IR.Label → List L.Reg) (t : L.Term) (is : List L.Instr) :
    List L.Reg × List (L.Reg × L.Reg) :=
  -- A backward fold, as `liveBeforeIn`: no stack per instruction.
  is.foldr (fun i r => (insAll L (L.uses i) (dropDefs L (L.defs i) r.1), instrPairs i r.1 ++ r.2)) (liveOutIn L bk Lv t, [])

theorem bodyScan_cons {bk : Blocks L} {Lv : IR.Label → List L.Reg} {t : L.Term} {i : L.Instr} {is : List L.Instr} :
    bodyScan bk Lv t (i :: is) =
      (insAll L (L.uses i) (dropDefs L (L.defs i) (bodyScan bk Lv t is).1),
        instrPairs i (bodyScan bk Lv t is).1 ++ (bodyScan bk Lv t is).2) := rfl

theorem bodyScan_fst (bk : Blocks L) (Lv : IR.Label → List L.Reg) (t : L.Term) :
    ∀ is, (bodyScan bk Lv t is).1 = liveBeforeIn L bk Lv is t
  | [] => rfl
  | i :: is => by
    rw [bodyScan_cons, bodyScan_fst bk Lv t is, liveBeforeIn_eq, liveBeforeIn_eq]; rfl

/-- Each element of `ps` against each other element of `ps ++ qs`. -/
def against (ps qs : List L.Reg) : List (L.Reg × L.Reg) :=
  ps.flatMap fun p => (ps ++ qs).filterMap fun v => if v = p then none else some (p, v)

/-- A block's pairs: its parameters, and its body's. -/
def blockPairs (bk : Blocks L) (Lv : IR.Label → List L.Reg) (lb : IR.Label × L.Block) : List (L.Reg × L.Reg) :=
  against (L.bParams lb.2) (Lv lb.1) ++ (bodyScan bk Lv (L.term lb.2) (L.body lb.2)).2

/-- A function's pairs, over its blocks, with `bk` the lookup of each
terminator's successors (their parameters, for what is live out). -/
def funcPairs (f : L.Func) (bk : Blocks L) (Lv : IR.Label → List L.Reg) : List (L.Reg × L.Reg) :=
  against ((L.fParams f)) [] ++ (L.blocks f).flatMap (blockPairs bk Lv)

/-! ### Adjacency -/

/-- Add an edge in both directions. -/
def addEdge (m : Std.HashMap Nat (List L.Reg)) (a b : L.Reg) : Std.HashMap Nat (List L.Reg) :=
  let m := m.insert (L.regId a) (b :: m.getD (L.regId a) [])
  m.insert (L.regId b) (a :: m.getD (L.regId b) [])

/-- The neighbours of `v`. -/
def nbrs (adj : Std.HashMap Nat (List L.Reg)) (v : L.Reg) : List L.Reg := adj.getD (L.regId v) []

theorem regEq {a b : L.Reg} (h : L.regId a = L.regId b) : a = b := by rw [← L.ofId_regId a, ← L.ofId_regId b, h]

theorem mem_nbrs_addEdge {m : Std.HashMap Nat (List L.Reg)} {a b v w : L.Reg} :
    w ∈ nbrs (addEdge m a b) v ↔ ((L.regId v) = (L.regId a) ∧ w = b) ∨ ((L.regId v) = (L.regId b) ∧ w = a) ∨ w ∈ nbrs m v := by
  unfold nbrs addEdge
  simp only [Std.HashMap.getD_insert, beq_iff_eq]
  by_cases h1 : (L.regId b) = (L.regId v) <;> by_cases h2 : (L.regId a) = (L.regId v) <;>
    simp only [h1, h2, ↓reduceIte, List.mem_cons]
  all_goals (constructor <;> intro h <;> (repeat' rcases h with h | h) <;> simp_all [eq_comm])

theorem nbrs_addEdge_mono {m : Std.HashMap Nat (List L.Reg)} {a b v w : L.Reg} (h : w ∈ nbrs m v) :
    w ∈ nbrs (addEdge m a b) v := mem_nbrs_addEdge.mpr (Or.inr (Or.inr h))

/-- Adjacency is symmetric (`Symm m`), and `addEdge` keeps it so. -/
def Symm (m : Std.HashMap Nat (List L.Reg)) : Prop := ∀ a b, b ∈ nbrs m a → a ∈ nbrs m b

theorem symm_addEdge {m : Std.HashMap Nat (List L.Reg)} (hs : Symm m) (a b : L.Reg) : Symm (addEdge m a b) := by
  intro x y hxy
  rcases mem_nbrs_addEdge.mp hxy with ⟨h, rfl⟩ | ⟨h, rfl⟩ | h
  · exact mem_nbrs_addEdge.mpr (Or.inr (Or.inl ⟨rfl, regEq h⟩))
  · exact mem_nbrs_addEdge.mpr (Or.inl ⟨rfl, regEq h⟩)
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
structure IG (L : Lang) where
  adj : Std.HashMap Nat (List L.Reg) := {}
  seen : Std.HashSet (Nat × Nat) := {}

/-- The key of an unordered pair of registers. -/
def key (a b : L.Reg) : Nat × Nat := if (L.regId a) ≤ (L.regId b) then ((L.regId a), (L.regId b)) else ((L.regId b), (L.regId a))

theorem key_comm (a b : L.Reg) : key a b = key b a := by
  unfold key; by_cases h : (L.regId a) ≤ (L.regId b) <;> by_cases h' : (L.regId b) ≤ (L.regId a) <;> simp [h, h'] <;> omega

theorem key_eq {a b c d : L.Reg} (h : key a b = key c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold key at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;>
    first
    | exact .inl ⟨regEq h.1, regEq h.2⟩
    | exact .inr ⟨regEq h.1, regEq h.2⟩
    | exact .inr ⟨regEq h.2, regEq h.1⟩
    | exact .inl ⟨regEq h.2, regEq h.1⟩

/-- Add the edge `a`–`b`, unless it is there. -/
def IG.add (g : IG L) (a b : L.Reg) : IG L :=
  if g.seen.contains (key a b) then g
  else { adj := addEdge g.adj a b, seen := g.seen.insert (key a b) }

/-- What the construction keeps: the adjacency is symmetric and a seen
pair is an edge. -/
structure IG.Inv (g : IG L) : Prop where
  symm : Symm g.adj
  seen : ∀ a b, g.seen.contains (key a b) = true → b ∈ nbrs g.adj a

theorem IG.inv_empty : IG.Inv ({} : IG L) where
  symm a b h := by simp [nbrs] at h
  seen a b h := by simp at h

theorem IG.add_mono {g : IG L} {a b v w : L.Reg} (h : w ∈ nbrs g.adj v) : w ∈ nbrs (g.add a b).adj v := by
  unfold IG.add; split
  · exact h
  · exact nbrs_addEdge_mono h

theorem IG.add_inv {g : IG L} (hg : g.Inv) (a b : L.Reg) : (g.add a b).Inv := by
  unfold IG.add; split
  · exact hg
  · refine ⟨symm_addEdge hg.symm a b, fun x y hxy => ?_⟩
    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hxy
      rcases hxy with e | e
      · rcases key_eq e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_nbrs_addEdge.mpr (.inl ⟨rfl, rfl⟩)
        · exact mem_nbrs_addEdge.mpr (.inr (.inl ⟨rfl, rfl⟩))
      · exact nbrs_addEdge_mono (hg.seen x y e)

theorem IG.add_mem {g : IG L} (hg : g.Inv) (a b : L.Reg) : b ∈ nbrs (g.add a b).adj a := by
  unfold IG.add; split
  · rename_i h; exact hg.seen a b h
  · exact mem_nbrs_addEdge.mpr (.inl ⟨rfl, rfl⟩)

/-- Add every pair of `ps`. -/
def IG.addAll (g : IG L) (ps : List (L.Reg × L.Reg)) : IG L := ps.foldl (fun g p => g.add p.1 p.2) g

theorem IG.addAll_spec : ∀ (ps : List (L.Reg × L.Reg)) {g : IG L}, g.Inv →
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
membership index, `LS L`), and the graph. -/
def scanIG (bk : Blocks L) (Lv : IR.Label → List L.Reg) (t : L.Term) (is : List L.Instr) (g : IG L) : LS L × IG L :=
  is.foldr (fun i r => (LS.step L i r.1, r.2.addAll (instrPairs i r.1.1))) (LS.ofList (liveOutIn L bk Lv t), g)

theorem scanIG_cons {bk : Blocks L} {Lv : IR.Label → List L.Reg} {t : L.Term} {i : L.Instr} {is : List L.Instr}
    {g : IG L} : scanIG bk Lv t (i :: is) g =
      (LS.step L i (scanIG bk Lv t is g).1,
        (scanIG bk Lv t is g).2.addAll (instrPairs i (scanIG bk Lv t is g).1.1)) := rfl

theorem scanIG_spec (bk : Blocks L) (Lv : IR.Label → List L.Reg) (t : L.Term) :
    ∀ (is : List L.Instr) {g : IG L}, g.Inv →
      (scanIG bk Lv t is g).1.1 = (bodyScan bk Lv t is).1 ∧ (scanIG bk Lv t is g).1.Good ∧ (scanIG bk Lv t is g).2.Inv ∧
        (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (scanIG bk Lv t is g).2.adj v) ∧
        ∀ p ∈ (bodyScan bk Lv t is).2, p.2 ∈ nbrs (scanIG bk Lv t is g).2.adj p.1
  | [], _, hg => ⟨rfl, LS.good_ofList _, hg, fun _ _ h => h, by simp [bodyScan]⟩
  | i :: is, g, hg => by
    obtain ⟨h1, hgood, h2, h3, h4⟩ := scanIG_spec bk Lv t is hg
    have ha := IG.addAll_spec (instrPairs i (scanIG bk Lv t is g).1.1) h2
    have hs := LS.step_spec (i := i) hgood
    rw [scanIG_cons, bodyScan_cons]
    refine ⟨by rw [hs.1, h1], hs.2, ha.1, fun v w h => ha.2.1 v w (h3 v w h), ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [← h1] at hp; exact ha.2.2 p hp
    · exact ha.2.1 _ _ (h4 p hp)

/-- A block's part of the graph: its parameters' pairs, then its body's. -/
def blockIG (bk : Blocks L) (Lv : IR.Label → List L.Reg) (g : IG L) (lb : IR.Label × L.Block) : IG L :=
  (scanIG bk Lv (L.term lb.2) (L.body lb.2) (g.addAll (against (L.bParams lb.2) (Lv lb.1)))).2

theorem blockIG_spec (bk : Blocks L) (Lv : IR.Label → List L.Reg) (lb : IR.Label × L.Block) {g : IG L} (hg : g.Inv) :
    (blockIG bk Lv g lb).Inv ∧ (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (blockIG bk Lv g lb).adj v) ∧
      ∀ p ∈ blockPairs bk Lv lb, p.2 ∈ nbrs (blockIG bk Lv g lb).adj p.1 := by
  have ha := IG.addAll_spec (against (L.bParams lb.2) (Lv lb.1)) hg
  obtain ⟨_, _, h2, h3, h4⟩ := scanIG_spec bk Lv (L.term lb.2) (L.body lb.2) ha.1
  refine ⟨h2, fun v w h => h3 v w (ha.2.1 v w h), fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h3 _ _ (ha.2.2 p hp)
  · exact h4 p hp

theorem blocksIG_spec (bk : Blocks L) (Lv : IR.Label → List L.Reg) :
    ∀ (bs : List (IR.Label × L.Block)) {g : IG L}, g.Inv →
      (bs.foldl (blockIG bk Lv) g).Inv ∧ (∀ v w, w ∈ nbrs g.adj v → w ∈ nbrs (bs.foldl (blockIG bk Lv) g).adj v) ∧
        ∀ p ∈ bs.flatMap (blockPairs bk Lv), p.2 ∈ nbrs (bs.foldl (blockIG bk Lv) g).adj p.1
  | [], _, hg => ⟨hg, fun _ _ h => h, by simp⟩
  | lb :: bs, g, hg => by
    have hb := blockIG_spec bk Lv lb hg
    have ih := blocksIG_spec bk Lv bs hb.1
    refine ⟨ih.1, fun v w h => ih.2.1 v w (hb.2.1 v w h), fun p hp => ?_⟩
    rw [List.flatMap_cons] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih.2.1 _ _ (hb.2.2 p hp)
    · exact ih.2.2 p hp

/-- The function's graph: the parameters' pairs, then each block's. -/
def funcIG (f : L.Func) (bk : Blocks L) (Lv : IR.Label → List L.Reg) : IG L :=
  (L.blocks f).foldl (blockIG bk Lv) (({} : IG L).addAll (against ((L.fParams f)) []))

theorem funcIG_spec (f : L.Func) (bk : Blocks L) (Lv : IR.Label → List L.Reg) :
    (funcIG f bk Lv).Inv ∧ ∀ p ∈ funcPairs f bk Lv, p.2 ∈ nbrs (funcIG f bk Lv).adj p.1 := by
  have ha := IG.addAll_spec (against ((L.fParams f)) []) IG.inv_empty
  have hb := blocksIG_spec bk Lv (L.blocks f) ha.1
  refine ⟨hb.1, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hb.2.1 _ _ (ha.2.2 p hp)
  · exact hb.2.2 p hp

/-! ### Colouring -/

/-- The least colour from `c` not in `ex`, the colours of `ex` also in
the set `s` (membership tests in expected constant time, a hash set's;
the list bounds the search). -/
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
def pick (adj pref : Std.HashMap Nat (List L.Reg)) (col : Std.HashMap Nat Nat) (v : L.Reg) : Nat :=
  let ex := (nbrs adj v).filterMap fun w => col[(L.regId w)]?
  -- The neighbours' colours as a set, built once for the vertex.
  let s := Std.HashSet.ofList ex
  match ((pref.getD (L.regId v) []).filterMap fun w => col[(L.regId w)]?).find? (fun c => !s.contains c) with
  | some c => c
  | none => firstFree ex s (fun _ => Std.HashSet.contains_ofList) 0

theorem pick_not_mem {adj pref : Std.HashMap Nat (List L.Reg)} {col : Std.HashMap Nat Nat} {v w : L.Reg}
    (hw : w ∈ nbrs adj v) {c : Nat} (hc : col[(L.regId w)]? = some c) : pick adj pref col v ≠ c := by
  have hex : c ∈ (nbrs adj v).filterMap fun w => col[(L.regId w)]? := List.mem_filterMap.mpr ⟨w, hw, hc⟩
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
def cstep (adj pref : Std.HashMap Nat (List L.Reg)) (col : Std.HashMap Nat Nat) (v : L.Reg) : Std.HashMap Nat Nat :=
  if col.contains (L.regId v) then col else col.insert (L.regId v) (pick adj pref col v)

def colourAll (adj pref : Std.HashMap Nat (List L.Reg)) (order : List L.Reg) : Std.HashMap Nat Nat :=
  order.foldl (cstep adj pref) {}

/-- A partial colouring separates neighbours: two distinct registers
that are neighbours, both coloured, have different colours. -/
def Proper (adj : Std.HashMap Nat (List L.Reg)) (col : Std.HashMap Nat Nat) : Prop :=
  ∀ a b, b ∈ nbrs adj a → (L.regId a) ≠ (L.regId b) → ∀ ca cb, col[(L.regId a)]? = some ca → col[(L.regId b)]? = some cb → ca ≠ cb

set_option linter.deprecated false in
theorem proper_step {adj pref : Std.HashMap Nat (List L.Reg)} (hs : Symm adj) {col : Std.HashMap Nat Nat}
    (hp : Proper adj col) (v : L.Reg) :
    Proper adj (cstep adj pref col v) := by
  unfold cstep
  split
  · exact hp
  · rename_i hv
    intro a b hab hne ca cb ha hb
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at ha hb
    by_cases h1 : (L.regId v) = (L.regId a) <;> by_cases h2 : (L.regId v) = (L.regId b)
    · exact absurd (h1.symm.trans h2) hne
    · rw [if_pos h1] at ha; rw [if_neg h2] at hb
      cases ha
      exact pick_not_mem (by rw [regEq h1]; exact hab) hb
    · rw [if_neg h1] at ha; rw [if_pos h2] at hb
      cases hb
      exact fun e => pick_not_mem (by rw [regEq h2]; exact hs a b hab) ha e.symm
    · rw [if_neg h1] at ha; rw [if_neg h2] at hb
      exact hp a b hab hne ca cb ha hb

theorem colourAll_foldl {adj pref : Std.HashMap Nat (List L.Reg)} (hs : Symm adj) :
    ∀ (order : List L.Reg) (col : Std.HashMap Nat Nat), Proper adj col →
      Proper adj (order.foldl (cstep adj pref) col) ∧
        (∀ v : L.Reg, col.contains (L.regId v) = true → (order.foldl (cstep adj pref) col).contains (L.regId v) = true) ∧
        ∀ v ∈ order, (order.foldl (cstep adj pref) col).contains (L.regId v) = true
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

theorem colourAll_proper {adj pref : Std.HashMap Nat (List L.Reg)} (hs : Symm adj) (order : List L.Reg) :
    Proper adj (colourAll adj pref order) ∧ ∀ v ∈ order, (colourAll adj pref order).contains (L.regId v) = true := by
  have := colourAll_foldl (pref := pref) hs order {} (fun a b _ _ ca cb ha _ => by simp at ha)
  exact ⟨this.1, this.2.2⟩

/-! ### The allocator -/

/-- Copy-related registers: the two sides of a copy (`Lang.copy`), an
edge's argument and the parameter it is passed to. -/
def prefOf (f : L.Func) (bk : Blocks L) : Std.HashMap Nat (List L.Reg) :=
  let rel : List (L.Reg × L.Reg) := (L.blocks f).flatMap fun lb =>
    (L.body lb.2).filterMap L.copy ++ (L.edges (L.term lb.2)).flatMap fun e => (paramsIn L bk (L.target e)).zip (L.args e)
  rel.foldl (fun m p => addEdge m p.1 p.2) {}


/-- The registers with an entry in an adjacency. -/
def adjKeys (adj : Std.HashMap Nat (List L.Reg)) : List L.Reg := adj.keys.map L.ofId

/-- A register with a neighbour has an entry. -/
theorem mem_adjKeys {adj : Std.HashMap Nat (List L.Reg)} {a b : L.Reg} (h : b ∈ nbrs adj a) :
    a ∈ adjKeys adj := by
  unfold adjKeys
  refine List.mem_map.mpr ⟨L.regId a, Std.HashMap.mem_keys.mpr ?_, L.ofId_regId a⟩
  apply Classical.byContradiction
  intro hn
  unfold nbrs at h
  rw [Std.HashMap.getD_eq_fallback hn] at h
  simp at h

/-- The registers in **dominance order**: the function's parameters, then
each block reachable from the entry in reverse postorder of a
depth-first walk from the entry (`Mach.postGo`, which lists the blocks
left last first), its parameters and then its instructions' definitions
in program order. A block's dominators come before it in any reverse
postorder of a walk from the entry (a dominator is an ancestor in the
walk's tree), so in strict SSA every register's definition comes after
the definitions that dominate it. For the reachable blocks of strict
SSA code, the full interference graph (every pair live together) is
chordal, and plain greedy colouring in this order, a reverse perfect
elimination order, colours it with the fewest colours, registers being
interchangeable (docs/design/SSA.md, 5.2; Rastello
and Bouchez Tichadou, *Register allocation*). The graph `funcIG` builds
is not that one: a copy's two sides do not interfere, which can break
chordality; `colourAll` prefers copy-related colours, which can add a
colour; and code in unreachable blocks or not in strict SSA is included.
So the order is a heuristic here. It is not part of correctness:
`respects` holds for any order that covers both ends of every
interference, and the order `colouring` uses does, as it ends with every
register of the function and every key of the adjacency (`adjKeys`),
which colours what this order misses (unreachable blocks, registers
without a definition). -/
def domOrder (f : L.Func) (ix : Std.HashMap IR.Label L.Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ (L.blocks f).map (·.1)) : List L.Reg :=
  let rpo := postGo L ix ((L.blocks f).map (·.1)) hall {} [.enter (L.entry f)] []
  (L.fParams f) ++ rpo.flatMap fun l =>
    match ix[l]? with
    | some b => (L.bParams b) ++ (L.body b).flatMap L.defs
    | none => []

/-- The colouring: each register's id to its colour. -/
def colouring (f : L.Func) : Std.HashMap Nat Nat :=
  -- Solve once: `liveIn L f` would solve again at every lookup.
  let sol := liveSol L f
  -- Look blocks up in an index: `Lang.block` scans the block list.
  let ix := (index L f)
  let bk : Blocks L := fun l => ix[l]?
  let g := funcIG f bk fun l => sol.get l
  colourAll g.adj (prefOf f bk) ((domOrder f ix (index_mem f) ++ (L.funcVregs f)) ++ adjKeys g.adj)

/-- The colour of every register: register `v` becomes register `σ v`. -/
def colour (f : L.Func) : L.Reg → L.Reg := fun v => L.ofId ((colouring f).getD (L.regId v) 0)

/-- **The allocator** for one function: its renaming by the colouring.
(The colouring is computed once, here: the compiled `colour f v` takes
both arguments at once, so `L.fRename (colour f)` would colour the
function again at every register.) -/
def func (f : L.Func) : L.Func :=
  let c := colouring f
  L.fRename (fun v => L.ofId (c.getD (L.regId v) 0)) f

theorem func_eq (f : L.Func) : func f = L.fRename (colour f) f := rfl

/-! ### The colouring separates every pair -/

/-- What the renaming's proof needs of `σ` (docs/design/SSA.md, 5.5): a
definition differs from what is live after it and from what the same
instruction defines (except a copy's source, `Lang.copy`), a block parameter
from the other parameters and from what is live at the start of the
block's body, a function parameter from the other parameters. -/
structure Respects (f : L.Func) (Lv : IR.Label → List L.Reg) (σ : L.Reg → L.Reg) : Prop where
  defs : ∀ l b, (L.block f) l = some b → ∀ pre i post, (L.body b) = pre ++ i :: post →
    ∀ d ∈ (L.defs i), ∀ v, (v ∈ liveBefore L f Lv post (L.term b) ∨ v ∈ (L.defs i)) → v ≠ d → (L.copy i) ≠ some (d, v) →
      σ d ≠ σ v
  params : ∀ l b, (L.block f) l = some b → ∀ p ∈ (L.bParams b), ∀ v ∈ (L.bParams b) ++ Lv l, v ≠ p → σ p ≠ σ v
  fparams : ∀ p ∈ (L.fParams f), ∀ v ∈ (L.fParams f), v ≠ p → σ p ≠ σ v

theorem mem_against {ps qs : List L.Reg} {p v : L.Reg} (hp : p ∈ ps) (hv : v ∈ ps ++ qs) (hne : v ≠ p) :
    (p, v) ∈ against ps qs := by
  unfold against
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨v, hv, by simp [hne]⟩⟩

theorem mem_bodyScan {f : L.Func} {Lv : IR.Label → List L.Reg} {t : L.Term} {i : L.Instr} {post : List L.Instr}
    {q : L.Reg × L.Reg} (hq : q ∈ instrPairs i (liveBefore L f Lv post t)) :
    ∀ pre, q ∈ (bodyScan (L.block f) Lv t (pre ++ i :: post)).2
  | [] => by
    rw [List.nil_append, bodyScan_cons, bodyScan_fst]
    exact List.mem_append_left _ hq
  | j :: pre => by
    rw [List.cons_append, bodyScan_cons]
    exact List.mem_append_right _ (mem_bodyScan hq pre)

theorem colour_eq (f : L.Func) : colour f = fun v =>
    L.ofId ((colourAll (funcIG f (L.block f) (liveIn L f)).adj (prefOf f (L.block f))
      ((domOrder f (index L f) (index_mem f) ++ (L.funcVregs f)) ++ adjKeys (funcIG f (L.block f) (liveIn L f)).adj)).getD (L.regId v) 0) := by
  show (fun v : L.Reg => L.ofId ((colourAll (funcIG f (fun l => (index L f)[l]?) (liveIn L f)).adj (prefOf f (fun l => (index L f)[l]?))
      ((domOrder f (index L f) (index_mem f) ++ (L.funcVregs f)) ++ adjKeys (funcIG f (fun l => (index L f)[l]?) (liveIn L f)).adj)).getD (L.regId v) 0)) = _
  rw [(index_lookup f)]

theorem colour_sep {f : L.Func} {p : L.Reg × L.Reg} (hp : p ∈ funcPairs f (L.block f) (liveIn L f)) (hne : p.2 ≠ p.1) :
    colour f p.1 ≠ colour f p.2 := by
  obtain ⟨hinv, hmem⟩ := funcIG_spec f (L.block f) (liveIn L f)
  have hadj := hmem p hp
  obtain ⟨hpr, hall⟩ := colourAll_proper (pref := prefOf f (L.block f)) hinv.symm
    ((domOrder f (index L f) (index_mem f) ++ (L.funcVregs f)) ++ adjKeys (funcIG f (L.block f) (liveIn L f)).adj)
  have c1 := hall p.1 (List.mem_append_right _ (mem_adjKeys hadj))
  have c2 := hall p.2 (List.mem_append_right _ (mem_adjKeys (hinv.symm _ _ hadj)))
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at c1 c2
  obtain ⟨a, ha⟩ := c1
  obtain ⟨b, hb⟩ := c2
  have hid : L.regId p.1 ≠ L.regId p.2 := fun e => hne (regEq e).symm
  have := hpr p.1 p.2 hadj hid a b ha hb
  rw [colour_eq]
  simp only [Std.HashMap.getD_eq_getD_getElem?, ha, hb, Option.getD_some, ne_eq]
  intro e
  exact this (by simpa [L.regId_ofId] using congrArg L.regId e)

theorem block_pairs_mem {f : L.Func} {l : IR.Label} {b : L.Block} (hb : (L.block f) l = some b) {q : L.Reg × L.Reg}
    (hq : q ∈ blockPairs (L.block f) (liveIn L f) (l, b)) : q ∈ funcPairs f (L.block f) (liveIn L f) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(l, b), L.block_mem hb, hq⟩)

/-- **The colouring separates every pair** the renaming's proof needs. -/
theorem respects (f : L.Func) : Respects f (liveIn L f) (colour f) where
  defs l b hb pre i post hbody d hd v hv hne hcp := by
    have hq : (d, v) ∈ instrPairs i (liveBefore L f (liveIn L f) post (L.term b)) := by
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

end VerifiedCC.Backend.Mach.Regalloc
