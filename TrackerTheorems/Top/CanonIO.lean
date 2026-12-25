/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Heap
import TrackerTheorems.Top.World
import TrackerTheorems.NautyCanonIO.Canon

/-!
# The full description of a row that calls `putchar`, `getchar`, `malloc` and `free`

A row in a world whose library has `putchar`, `getchar`, `malloc` and
`free` (`HeapLib`), whose derivation waits only in calls of these, each
`malloc` with room and each `free` of a live heap block or null
(`HeapW`: `PutW`, `GetW`, `MallocWait` with `MallocRoom`, `FreeWait`
with `FreeRoom`), has the execution of `realizable` from the responses
of `putW_good`, `getW_good`, `mallocW_good` and `freeW_good`, with no
path property (`Z` true: the room each `malloc` response needs is the
waiting state's own fact, which `main`'s derivation proves). So its
derivations' facts (`GBase`) are its facts (`GBase.genHeap`), and
`c_run` follows (`GBase.c_run_heap`).

For nauty's `canonio` row (`TrackerTheorems/NautyCanonIO/Canon.lean`),
in the world `worldOf G` with the plan `Plan.says (worldOf G) Pt`,
`canon_c_run` is that description, and `canonIO_of` the C conjunct of
`CanonStatement` from a derivation for each graph.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-- The world's library has `putchar`, `getchar`, `malloc` and `free`. -/
def HeapLib (W : World) : Prop :=
  LibFn.putchar ∈ W.libc ∧ LibFn.getchar ∈ W.libc ∧ LibFn.malloc ∈ W.libc ∧ LibFn.free ∈ W.libc

/-- **The waiting states of a row that calls `putchar`, `getchar`,
`malloc` and `free`**, in the world `W`, for the link `L`, the symbol
addresses `syms` and the image area `A`: a call of `putchar` or of
`getchar`, a call of `malloc` with room in the environment of the world
(`MallocRoom`), or a call of `free` of a live heap block or null
(`FreeRoom`). -/
def HeapW (W : World) (L : Linked) (syms : String → Nat) (A : Nat → Prop) (c : State × List Event) : Prop :=
  PutW c ∨ GetW c ∨ (MallocWait c ∧ MallocRoom (envOf W L syms A) c) ∨ (FreeWait c ∧ FreeRoom c)

/-- They are pending in calls of the world's library (`GBase.wt_callW`). -/
theorem heapW_callW {W : World} (hl : HeapLib W) {L : Linked} {syms : String → Nat} {A : Nat → Prop}
    {c : State × List Event} (h : HeapW W L syms A c) : CallW W c := by
  rcases h with h | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact putW_callW hl.1 h
  · exact getW_callW hl.2.1 h
  · exact mallocWait_callW hl.2.2.1 h
  · exact freeWait_callW hl.2.2.2 h

/-- **At each such waiting state a response goes on**, and keeps
`Good`, in the world's environment: `putW_good`, `getW_good`,
`mallocW_good`, `freeW_good`. -/
theorem heapW_good {W : World} (hl : HeapLib W) {L : Linked} {syms : String → Nat} {A : Nat → Prop}
    (hsz : ∀ es, scalarSize L.target es (.int .int) = some 4) {c : State × List Event}
    (h : HeapW W L syms A c) (hg : Good c) :
    ∃ l c', (openLTS L (envOf W L syms A)).step c l c' ∧ ¬ (c' = c ∧ l = none) ∧
      ¬ (openLTS L (envOf W L syms A)).envBad c' ∧ Good c' := by
  rcases h with h | h | ⟨h, hr⟩ | ⟨h, hr⟩
  · exact putW_good (envOf_putchar hl.1) hsz h hg
  · exact getW_good (envOf_getchar hl.2.1) hsz h hg
  · exact mallocW_good (envOf_malloc hl.2.2.1) h hr hg
  · exact freeW_good (envOf_free hl.2.2.2) h hr hg

variable {units : List Ast.Program} {W : World} {R : Plan W}

/-- **The facts of a row that waits only in `HeapW`**: its derivations'
facts, and the execution of `realizable` from the responses of
`heapW_good` (`GBase.exec_of_respond`, `Z` true). -/
def GBase.genHeap (F : GBase units W R) (hl : HeapLib W)
    (hsz : ∀ os, UnitOpts os units → ∀ es, scalarSize (linkOf units os).target es (.int .int) = some 4)
    (hWt : ∀ os, UnitOpts os units → ∀ syms A c, F.Wt os syms A c → HeapW W (linkOf units os) syms A c) :
    GFacts units W R where
  toGBase := F
  exec os ho := F.exec_of_respond os ho (fun _ => True) trivial
    (fun _ hw hg _ =>
      let ⟨l, c', hs, hn, he, hg'⟩ := heapW_good hl (hsz os ho) (hWt os ho _ _ _ hw) hg
      ⟨l, c', hs, hn, he, hg', trivial⟩)
    fun _ _ _ _ _ _ => trivial

/-- **The full description of such a row**: `GFacts.c_run` of
`GBase.genHeap`. -/
theorem GBase.c_run_heap (F : GBase units W R) (hl : HeapLib W)
    (hsz : ∀ os, UnitOpts os units → ∀ es, scalarSize (linkOf units os).target es (.int .int) = some 4)
    (hWt : ∀ os, UnitOpts os units → ∀ syms A c, F.Wt os syms A c → HeapW W (linkOf units os) syms A c) :
    CSpecOf units W R.Tgt :=
  GFacts.c_run (F.genHeap hl hsz hWt)

/-! ### nauty's `canonio` row -/

open TrackerTheorems.Graphs TrackerTheorems.NautyCanonIO

theorem heapLib_worldOf {n : Nat} (G : Graph n) : HeapLib (worldOf G) := by
  simp [HeapLib, worldOf]

/-- A text of bytes: every character below 256. -/
theorem bytes_map_ofNat (bs : List (BitVec 8)) : Bytes (bs.map fun b => Char.ofNat b.toNat) := by
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨b, -, rfl⟩ := hc
  have hb := b.isLt
  have hv : b.toNat.IsValidChar := Or.inl (by omega)
  simp [Char.ofNat, Char.ofNatAux, hv, Char.toNat]
  omega

/-- The output `outOf σ C` is a text of bytes (`Plan.says`'s premise). -/
theorem outOf_bytes {n : Nat} (σ : Perm n) (C : Graph n) : ∃ T, (· = outOf σ C) T ∧ Bytes T :=
  ⟨_, rfl, bytes_map_ofNat _⟩

/-- **The C theorem of the `canonio` row on `G`** with the fact that it
writes `out`, from its derivations' facts in the world `worldOf G` with
the plan `Plan.says`, when they wait only in `HeapW`. -/
theorem canon_c_run {n : Nat} {G : Graph n} {out : List Char} (hb : ∃ T, (· = out) T ∧ Bytes T)
    (F : GBase General.units (worldOf G) (Plan.says (worldOf G) (· = out) hb))
    (hsz : ∀ os, UnitOpts os General.units → ∀ es,
      scalarSize (linkOf General.units os).target es (.int .int) = some 4)
    (hWt : ∀ os, UnitOpts os General.units → ∀ syms A c, F.Wt os syms A c →
      HeapW (worldOf G) (linkOf General.units os) syms A c) :
    CSpecOf General.units (worldOf G) (Says (worldOf G) (· = out)) :=
  F.c_run_heap (heapLib_worldOf G) hsz hWt

/-- **The C conjunct of `CanonStatement`** (`LvccNautyProofs.IOConjunct`),
for `canon` and `labOf`, from the `canonio` row's derivations' facts on
each graph of 1 to `nMax` vertices, waiting only in `HeapW`. -/
theorem canonIO_of (canon : (n : Nat) → Graph n → Graph n) (labOf : (n : Nat) → Graph n → Perm n)
    (hsz : ∀ os, UnitOpts os General.units → ∀ es,
      scalarSize (linkOf General.units os).target es (.int .int) = some 4)
    (F : ∀ n, 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      GBase General.units (worldOf G) (Plan.says (worldOf G) (· = outOf (labOf n G) (canon n G)) (outOf_bytes _ _)))
    (hWt : ∀ n h₁ h₂ G, ∀ os, UnitOpts os General.units → ∀ syms A c, (F n h₁ h₂ G).Wt os syms A c →
      HeapW (worldOf G) (linkOf General.units os) syms A c) :
    ∀ n, 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      CSpecOf General.units (worldOf G) (Says (worldOf G) (· = outOf (labOf n G) (canon n G))) :=
  fun n h₁ h₂ G => canon_c_run _ (F n h₁ h₂ G) hsz (hWt n h₁ h₂ G)

end TrackerTheorems.Top
