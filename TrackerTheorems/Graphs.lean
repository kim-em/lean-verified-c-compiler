/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Graphs, relabelling and isomorphism, and nauty's packed form (TRUSTED)

The vocabulary of nauty's general theorem (to come, `TrackerTheorems/NautyCanon/Canon.lean`):
what a graph is, what relabelling it by a permutation does, when two graphs are
isomorphic, and the bytes nauty 2.9.3 keeps a graph and a labelling in, as the
row's build lays them out (`-DWORDSIZE=64`, `MAXN` 0: a `setword` is an
`unsigned long`, 8 bytes, a row is `m = ⌈n/64⌉` of them, for any `n`; `int` is
4 bytes; x86-64 is little-endian).

This repository does not depend on Mathlib, so `Perm` is a function with a
two-sided inverse rather than `Equiv.Perm`. Nothing here mentions the semantics.
-/

namespace TrackerTheorems.Graphs

/-- **A simple graph on the vertices `0, …, n-1`**: a symmetric adjacency with no
loops. (nauty's dense mode also takes digraphs and loops, `options.digraph`; the
theorems are about simple graphs only.) -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

/-- **A permutation of `0, …, n-1`**: a function `fn` with a two-sided inverse
`inv`. -/
structure Perm (n : Nat) where
  fn : Fin n → Fin n
  inv : Fin n → Fin n
  inv_fn : ∀ i, inv (fn i) = i
  fn_inv : ∀ i, fn (inv i) = i

/-- **`G` relabelled by `σ`**, as nauty relabels a graph by its labelling `lab`:
vertices `i` and `j` of the result are adjacent when vertices `σ i` and `σ j` of `G`
are. So vertex `i` of the result is vertex `σ i` of `G`, and nauty's canonical graph
`canong` is `g` relabelled by the `lab` it returns (its row `i` is row `lab[i]` of
`g`, permuted; `updatecan`, naugraph.c). -/
def Graph.relabel {n : Nat} (G : Graph n) (σ : Perm n) : Graph n where
  adj i j := G.adj (σ.fn i) (σ.fn j)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

/-- **`G` and `H` are isomorphic**: some relabelling of `G` is `H`. -/
def Iso {n : Nat} (G H : Graph n) : Prop :=
  ∃ σ : Perm n, G.relabel σ = H

/-- The number of 64-bit `setword`s in a row of an `n`-vertex graph, `m`:
nauty's `SETWORDSNEEDED(n)`, `((n-1) >> 6) + 1`, for `n ≥ 1`. -/
def words (n : Nat) : Nat := (n - 1) / 64 + 1

/-- A 32-bit word's four bytes, low byte first (x86-64 stores an `int` so). -/
def le32 (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- A 64-bit word's eight bytes, low byte first (x86-64 stores an
`unsigned long` so). -/
def le64 (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun b => w.extractLsb' (8 * b) 8

/-- **Word `k` of row `i` of `G`, packed as nauty packs it**: vertex `j` is in row
`i` when `G.adj i j`, at word `j / 64` of the row and at bit `63 - j % 64` of that
word, counting from the least significant bit (nauty's `bit[j % 64]`, which is
`0x8000000000000000 >> (j % 64)`; `ISELEMENT`, `ADDELEMENT`). -/
def Graph.word {n : Nat} (G : Graph n) (i : Fin n) (k : Nat) : BitVec 64 :=
  (List.finRange n).foldl
    (fun w j => if G.adj i j && j.val / 64 == k then w ||| BitVec.twoPow 64 (63 - j.val % 64) else w) 0

/-- **`G` as nauty's packed graph**: rows `0, …, n-1` in order, each `words n`
words, each word low byte first (`GRAPHROW(g, i, m)` is `g + m * i`):
`8 * n * words n` bytes. -/
def Graph.bytes {n : Nat} (G : Graph n) : List (BitVec 8) :=
  (List.finRange n).flatMap fun i => (List.range (words n)).flatMap fun k => le64 (G.word i k)

/-- **A labelling as nauty's `int lab[n]`**: `lab[i]` is `σ i`, each a 4-byte `int`,
low byte first: `4 * n` bytes. -/
def Perm.bytes {n : Nat} (σ : Perm n) : List (BitVec 8) :=
  (List.finRange n).flatMap fun i => le32 (BitVec.ofNat 32 (σ.fn i).val)

end TrackerTheorems.Graphs
