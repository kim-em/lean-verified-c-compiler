/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Live
import Std.Data.HashMap

/-!
# Placing the colours (`place`)

The allocator (`Backend/X64/Regalloc.lean`) renames every virtual
register of a function to its colour. `place` gives each colour of the
renamed function a location (docs/design/SSA.md, 5.2 step 5): the
colours are ranked by spill weight, the heaviest `|allocatable|` go to
the callee-saved registers `allocatable` in order, and the rest each to
its own spill slot, numbered by rank. The result is injective and uses
only `allocatable` (`place_valid`, SSA.md's A5), whatever the ranking.

**Spill weight.** Each mention of a colour (a function parameter, or a
block's parameter, instruction operand or terminator operand) adds
`8 ^ d`, where `d` approximates the loop depth of its block (a
function parameter, as such, adds a fixed 1, whatever the depth of the
entry block; its mentions inside blocks are weighted as any other): the number
of back edges whose span contains it, capped at `maxDepth`. The back
edges are those of the depth-first walk liveness uses (`Mx.blockOrder`):
an edge to a block at or before its source in reverse postorder. For the
blocks reachable from the entry, storage order plays no part; the walk
then starts again from each block not yet entered, in storage order, so
the depths of unreachable blocks can depend on it. A back edge's span is
the blocks from its target to its source in reverse postorder. A loop's
blocks need not lie in that span: with edges `1 → 2`, `2 → 3`, `2 → 1`
and `3 → 2`, the order can be `1, 2, 3`, and block 3, inside the loop of
`2 → 1`, is outside its span (it still counts for `3 → 2`). Blocks
outside a loop can also lie in a span. It is a heuristic: the weight
only orders the colours. The function's parameters count once. Ties are broken by the
colour, so the ranking is deterministic (PLAN.md, *Reproducibility*).
The weight only orders the colours; no proof depends on it.
-/

namespace VerifiedCC.Backend.X64

namespace Place

open Mx

/-- The cap on a block's approximate loop depth. -/
def maxDepth : Nat := 6

/-- The approximate loop depth of each block of `f`, in `f.blocks` order:
the number of back edges (in reverse postorder) whose span contains the
block, capped at `maxDepth`. Linear in the blocks and edges: each back
edge adds one at its span's start and removes it after its end, and a
running sum gives each position's count. -/
def depths (f : Func) : List Nat :=
  let rpo := (blockOrder f f.index f.index_mem).reverse
  let pos : Std.HashMap IR.Label Nat :=
    rpo.zipIdx.foldl (fun m q => if m.contains q.1 then m else m.insert q.1 q.2) ∅
  let diff : Array Int := f.blocks.foldl (fun d lb =>
    match pos[lb.1]? with
    | none => d
    | some s => lb.2.term.edges.foldl (fun d e =>
        match pos[e.target]? with
        | some t => if t ≤ s then (d.modify t (· + 1)).modify (s + 1) (· - 1) else d
        | none => d) d) (Array.replicate (rpo.length + 1) 0)
  let cnt : Array Nat :=
    (diff.foldl (fun (acc : Array Nat × Int) x => (acc.1.push (acc.2 + x).toNat, acc.2 + x)) (#[], 0)).1
  f.blocks.map fun lb => match pos[lb.1]? with
    | some p => min maxDepth (cnt.getD p 0)
    | none => 0

/-- Add `w` to the weight of `v`'s colour. -/
def bump (m : Std.HashMap Nat Nat) (w : Nat) (v : VReg) : Std.HashMap Nat Nat :=
  m.insert v.id (m.getD v.id 0 + w)

/-- The spill weight of every colour `f` mentions. -/
def weights (f : Func) : Std.HashMap Nat Nat :=
  let m0 := f.params.foldl (fun m p => bump m 1 p.2) ∅
  (f.blocks.zip (depths f)).foldl (fun m q => q.1.2.vregs.foldl (fun m v => bump m (8 ^ q.2) v) m) m0

/-- The colours with their weights, heaviest first, ties by colour. -/
def order (f : Func) : List (Nat × Nat) :=
  (weights f).toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)

/-- Each colour with its rank. -/
def ranks (f : Func) : List (Nat × Nat) := (order f).zipIdx.map fun q => (q.1.1, q.2)

/-- The ranks as a map. -/
def rankMap (l : List (Nat × Nat)) : Std.HashMap Nat Nat := l.foldl (fun m q => m.insert q.1 q.2) ∅

/-- The location of colour `c` of rank `r`, among `n` ranked colours: a
callee-saved register for the first `|allocatable|` ranks, a spill slot
by rank after them, and past those for a colour with no rank (none, for
a colour the function mentions). -/
def locOf (n : Nat) (r : Option Nat) (c : Nat) : Loc :=
  match r with
  | some i => if h : i < allocatable.length then .reg allocatable[i] else .spill (i - allocatable.length)
  | none => .spill (n + c)

theorem rankMap_mem : ∀ (l : List (Nat × Nat)) (m : Std.HashMap Nat Nat) {k i : Nat},
    (l.foldl (fun m q => m.insert q.1 q.2) m)[k]? = some i → (k, i) ∈ l ∨ m[k]? = some i
  | [], _, _, _, h => .inr h
  | (k', i') :: l, m, k, i, h => by
    rcases rankMap_mem l _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i hk
        cases h
        have : k' = k := by simpa using hk
        subst this; exact .inl (List.mem_cons_self ..)
      · exact .inr h

theorem ranks_mem {f : Func} {k i : Nat} (h : (k, i) ∈ ranks f) :
    i < (ranks f).length ∧ ∀ k', (k', i) ∈ ranks f → k' = k := by
  have key : ∀ {k i}, (k, i) ∈ ranks f → ∃ p, (order f)[i]? = some p ∧ p.1 = k := by
    intro k i h
    obtain ⟨q, hq, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨q.1, List.mem_zipIdx_iff_getElem?.mp hq, rfl⟩
  obtain ⟨p, hp, rfl⟩ := key h
  refine ⟨?_, fun k' h' => ?_⟩
  · have : i < (order f).length := by
      rcases Nat.lt_or_ge i (order f).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hp; cases hp
    simpa [ranks] using this
  · obtain ⟨p', hp', rfl⟩ := key h'
    rw [hp] at hp'; cases hp'; rfl

theorem locOf_reg {n : Nat} {r : Option Nat} {c : Nat} {R : Reg64} (h : locOf n r c = .reg R) :
    R ∈ allocatable := by
  unfold locOf at h
  split at h
  · split at h
    · cases h; exact List.getElem_mem ..
    · cases h
  · cases h

theorem locOf_inj {n : Nat} {ra rb : Option Nat} {a b : Nat}
    (hra : ∀ i, ra = some i → i < n) (hrb : ∀ i, rb = some i → i < n)
    (hab : ∀ i, ra = some i → rb = some i → a = b)
    (h : locOf n ra a = locOf n rb b) : a = b := by
  cases ra with
  | none =>
    cases rb with
    | none => simp only [locOf, Loc.spill.injEq] at h; omega
    | some j =>
      have := hrb j rfl
      simp only [locOf] at h
      split at h
      · cases h
      · simp only [Loc.spill.injEq] at h; omega
  | some i =>
    have hi := hra i rfl
    cases rb with
    | none =>
      simp only [locOf] at h
      split at h
      · cases h
      · simp only [Loc.spill.injEq] at h; omega
    | some j =>
      have : i = j := by
        simp only [locOf] at h
        split at h <;> split at h
        · simp only [Loc.reg.injEq] at h
          exact ((show allocatable.Nodup by decide).getElem_inj).mp h
        · cases h
        · cases h
        · simp only [Loc.spill.injEq] at h; omega
      subst this; exact hab i rfl rfl

end Place

/-- **The placement** of a renamed function's colours (module docstring). -/
def place (f : Mx.Func) : Assignment :=
  let rs := Place.ranks f
  let n := rs.length
  let rm := Place.rankMap rs
  ⟨fun v => Place.locOf n rm[v.id]? v.id⟩

/-- **A5**: the placement is valid for every function. -/
theorem place_valid (f : Mx.Func) : (place f).Valid f where
  inj v _ w _ h := by
    have hm : ∀ k i, (Place.rankMap (Place.ranks f))[k]? = some i → (k, i) ∈ Place.ranks f := by
      intro k i hk
      rcases Place.rankMap_mem _ _ hk with h' | h'
      · exact h'
      · simp at h'
    have := Place.locOf_inj (n := (Place.ranks f).length) (ra := (Place.rankMap (Place.ranks f))[v.id]?)
      (rb := (Place.rankMap (Place.ranks f))[w.id]?) (fun i hi => (Place.ranks_mem (hm _ _ hi)).1)
      (fun i hi => (Place.ranks_mem (hm _ _ hi)).1)
      (fun i ha hb => ((Place.ranks_mem (hm _ _ ha)).2 _ (hm _ _ hb)).symm) h
    cases v; cases w; simp only at this; rw [this]
  regs _ _ _ h := Place.locOf_reg h


/-- `place` for each function of `u`, computed once and keyed by the
function's name: emission asks for a function's assignment twice (for
its code and for its frame, `emitUnit`), so the back end builds this
table once per unit (`Backend.x64`) and passes its lookup, `placeFrom`,
which is `place` (`placeFrom_table`). The two are separate definitions
so that the table is a value the back end binds, not recomputed per
lookup. -/
def placeTable (u : Mx.Unit) : Std.HashMap String (Mx.Func × Assignment) :=
  u.funcs.foldl (fun m f => m.insert f.name.name (f, place f)) ∅

/-- A function's placement does not depend on its slots' type tables. -/
theorem place_tables (f : Mx.Func) (tb : IR.ObjTables) : place { f with tables := tb } = place f := rfl

/-- A function's assignment from the table: the entry under its name if
that entry is for a function with this very code (`Mx.Func.sameCode`; then the
two differ at most in their tables, which `place` does not read), else
`place` (a function not in the unit, or one whose name another function
of the unit shares). One hash lookup and one comparison of the
function's code with the entry's, whose blocks and positions
`withPtrEq` compares at once when they are the same objects, as they
are when emission passes the unit's own functions. -/
def placeFrom (t : Std.HashMap String (Mx.Func × Assignment)) (g : Mx.Func) : Assignment :=
  match t[g.name.name]? with
  | some p =>
      if p.1.sameCode g then p.2
      else place g
  | none => place g

theorem placeTable_mem : ∀ (l : List Mx.Func) (m : Std.HashMap String (Mx.Func × Assignment))
    {k : String} {p : Mx.Func × Assignment},
    (l.foldl (fun m f => m.insert f.name.name (f, place f)) m)[k]? = some p →
      p.2 = place p.1 ∨ m[k]? = some p
  | [], _, _, _, h => .inr h
  | f :: l, m, k, p, h => by
    rcases placeTable_mem l _ h with h | h
    · exact .inl h
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · cases h; exact .inl rfl
      · exact .inr h

theorem placeFrom_table (u : Mx.Unit) : placeFrom (placeTable u) = place := by
  funext g
  simp only [placeFrom]
  split
  · rename_i p h
    split
    · rename_i he
      have he : g = { p.1 with tables := g.tables } := Mx.Func.sameCode_eq he
      rcases placeTable_mem _ _ h with h | h
      · rw [h, he]; exact (place_tables p.1 g.tables).symm
      · simp at h
    · rfl
  · rfl

end VerifiedCC.Backend.X64
