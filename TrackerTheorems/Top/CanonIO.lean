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
`free` (`HeapLib`), whose derivation waits only in calls of these, at
any position their returns fill (`HeapW`: `PutWx`, `GetWx`, `MallocW`,
`FreeW`, `TrackerTheorems/Top/Heap.lean`), has the execution of
`realizable` when it gives room at each `malloc` wait of that execution's
path (`HeapRow`).

The room is not a fact of every waiting state of the derivation: with
the image area covering every address, or with the stack held at the
wait covering the free addresses, or on another startup (foreign static
objects spread over the address space), or after earlier placements that
leave no gap, no allocation can be placed, and the derivation must still
classify that wait as a wait. So `Wt` carries only the shape of the wait
(`HeapRow.wt`), and the room is asked only where
`GBase.exec_of_respond` asks for a response, at a state with `Good` and a
path property `Z` of the row's choosing (`HeapRow.room`: at the waits of
`F.Wt` at the grid symbols with the empty image area that have `Good`,
`Z` and `MallocW`). `Z` is a set of states closed under the transitions
that path may take: it holds at the state the path starts from
(`HeapRow.z₀`: the call in at `main`'s grid address on `startMem`, which
fixes the startup), is kept by the steps of the world's environment at
the grid symbols with the empty image area from program states, whatever
their call-out witnesses (`HeapRow.z_step`), and by the return steps at
`putchar`, `getchar` and `free` waits with `Good` and `Z` whose
destination is no environment breach (`HeapRow.z_ret`: every compliant
response, `putchar`'s `EOF` included), and at each `malloc` wait it
covers the row chooses one response, the room's, every non-breaching
destination of which has `Z` (`MallocRoom`). So `Z` is an invariant
from the fixed startup, not a single execution: it contains every state
reachable from `startMem` under all program steps (from every non-wait
member, `main`'s final return included, whatever the call-out
witnesses) and all compliant responses (`putchar`'s `EOF` included),
with the row's one chosen response at each `malloc` wait, and room is
required at every member of it that is a wait of `F.Wt` at the grid
symbols with the empty image area with `Good` and `MallocW`. Taking `Z`
the least such set excludes the other startups and placements. From these,
`GBase.genHeap` gives the row's facts (`GFacts`), and `GBase.c_run_heap`
its full description.

For nauty's `canonio` row (`TrackerTheorems/NautyCanonIO/Canon.lean`),
in the world `worldOf G` with the plan `Plan.says (worldOf G) (· = out)`
(its byte witness `outOf_bytes`), `canon_c_run` is the C theorem with the
fact `Says (worldOf G) (· = out)`, and `canonIO_of` the third conjunct of
`CanonStatement`, for `1 ≤ n ≤ nMax`, from a `GBase` and a `HeapRow` for
each such graph.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-- The world's library has `putchar`, `getchar`, `malloc` and `free`. -/
def HeapLib (W : World) : Prop :=
  LibFn.putchar ∈ W.libc ∧ LibFn.getchar ∈ W.libc ∧ LibFn.malloc ∈ W.libc ∧ LibFn.free ∈ W.libc

/-- **The waiting states of a row that calls `putchar`, `getchar`,
`malloc` and `free`**: a pending call of one of them, at any position its
return fills, with the ABI arguments and the result type, as
`rt.ty.nonAtomic`, each response needs (`PutWx`, `GetWx`, `MallocW`, `FreeW`; the call step
checks the source prototype), and for `free` the argument null or a live
heap block's address in the waiting memory. -/
def HeapW (c : State × List Event) : Prop := PutWx c ∨ GetWx c ∨ MallocW c ∨ FreeW c

/-- They are pending in calls of the world's library (`GBase.wt_callW`). -/
theorem heapW_callW {W : World} (hl : HeapLib W) {c : State × List Event} (h : HeapW c) : CallW W c := by
  rcases h with h | h | h | h
  · exact libWait_callW (fn := .putchar) hl.1 h
  · exact libWait_callW (fn := .getchar) hl.2.1 h
  · exact libWait_callW (fn := .malloc) hl.2.2.1 h
  · exact libWait_callW (fn := .free) hl.2.2.2 h

variable {units : List Ast.Program} {W : World} {R : Plan W}

/-- **What a row that waits only in `HeapW` gives for its execution**
(module documentation), for `Eg` the world's environment at the grid
symbols with the empty image area and `c₀` the state after the call in
at `main`'s grid address on `startMem` (`GBase.exec_of_respond`'s path
start): its waits are `HeapW` (`wt`); a set of states `Z` of the row's
choosing holds at `c₀` (`z₀`), is kept by `Eg`'s steps from its program
states (`z_step`) and by `Eg`'s return steps at its `putchar`, `getchar`
and `free` waits with `Good` whose destination is no environment breach
(`z_ret`); and at each wait of `F.Wt` at the grid symbols with the empty
image area that has `Good`, `Z` and `MallocW`, there is room, every
non-breaching destination of whose response has `Z` (`room`). `Z` is
an invariant from `c₀`: closed under every program step from each of
its non-wait members (`main`'s final return included) and every
non-breaching response at its `putchar`, `getchar` and `free` waits, with
one response, the room's, chosen at each `malloc` wait it contains. -/
structure HeapRow (F : GBase units W R) where
  wt : ∀ os, UnitOpts os units → ∀ syms A c, F.Wt os syms A c → HeapW c
  Z : List Compile.Opts → State × List Event → Prop
  z₀ : ∀ os, UnitOpts os units →
    Z os (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) []
      (startMem (linkOf units os)), [.callIn (gridSyms (linkOf units os) "main") [] [] 0 0])
  z_step : ∀ os, UnitOpts os units → ∀ c l c', Z os c → (∀ stk m, c.1 ≠ .wait stk m) →
    (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step c l c' →
      Z os c'
  z_ret : ∀ os, UnitOpts os units → ∀ c r ops c', Z os c → Good c → PutWx c ∨ GetWx c ∨ FreeW c →
    (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step
      c (some (.extRet r ops)) c' →
    ¬ (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).envBad c' →
      Z os c'
  room : ∀ os, UnitOpts os units → ∀ c, F.Wt os (gridSyms (linkOf units os)) (fun _ => False) c → Good c →
    Z os c → MallocW c →
      MallocRoom (Z os) (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False) c

/-- The size of `int` in a link of the tracker (x86-64 Linux). -/
theorem linkOf_int (os : List Compile.Opts) (es : Array EnumInfo) :
    scalarSize (linkOf units os).target es (.int .int) = some 4 := rfl

/-- **The facts of a row that waits only in `HeapW`**: its derivations'
facts, and the execution of `realizable` (`GBase.exec_of_respond`, with
the path property `HeapRow.Z`) from the responses of `putWx_good`,
`getWx_good`, `freeWx_good` and `mallocWx_good` (with the room of
`HeapRow.room`). -/
def GBase.genHeap (F : GBase units W R) (hl : HeapLib W) (H : HeapRow F) : GFacts units W R where
  toGBase := F
  exec os ho := F.exec_of_respond os ho (H.Z os) (H.z₀ os ho)
    (fun c hw hg hz => by
      have hh := H.wt os ho _ _ c hw
      have hsz := linkOf_int (units := units) os
      have hother : PutWx c ∨ GetWx c ∨ FreeW c →
          ∃ l c', (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step
            c l c' ∧ ¬ (c' = c ∧ l = none) ∧
            ¬ (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).envBad c' ∧
            Good c' ∧ H.Z os c' := fun ho' => by
        obtain ⟨r, ops, c', hs, he, hg'⟩ : ∃ r ops c',
            (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step
              c (some (.extRet r ops)) c' ∧
            ¬ (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).envBad
              c' ∧ Good c' := by
          rcases ho' with h | h | h
          · exact putWx_good (envOf_putchar hl.1) hsz h hg
          · exact getWx_good (envOf_getchar hl.2.1) hsz h hg
          · exact freeWx_good (envOf_free hl.2.2.2) h hg
        exact ⟨_, c', hs, by simp, he, hg', H.z_ret os ho c r ops c' hz hg ho' hs he⟩
      rcases hh with h | h | h | h
      · exact hother (.inl h)
      · exact hother (.inr (.inl h))
      · obtain ⟨r, ops, c', hs, he, hg', hz'⟩ :=
          mallocWx_good (envOf_malloc hl.2.2.1) h (H.room os ho c hw hg hz h) hg
        exact ⟨_, c', hs, by simp, he, hg', hz'⟩
      · exact hother (.inr (.inr h)))
    fun c l c' hz hnw hs => H.z_step os ho c l c' hz hnw hs

/-- **The full description of such a row**: `GFacts.c_run` of
`GBase.genHeap`. -/
theorem GBase.c_run_heap (F : GBase units W R) (hl : HeapLib W) (H : HeapRow F) : CSpecOf units W R.Tgt :=
  GFacts.c_run (F.genHeap hl H)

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

/-- **The C theorem of the `canonio` row on `G`** with the fact
`Says (worldOf G) (· = out)` (`Common.Says`: the empty termination; a
nonempty terminating trace that writes `out` with no failed output call,
or a prefix of `out` after a failed one; a divergence pending in a call of
the world's library with a prefix of `out` written; an environment
breach with a prefix of `out` written before the breaking event), from
its derivations' facts in the world `worldOf G` with the plan
`Plan.says`, and a `HeapRow` for them. -/
theorem canon_c_run {n : Nat} {G : Graph n} {out : List Char} (hb : ∃ T, (· = out) T ∧ Bytes T)
    (F : GBase General.units (worldOf G) (Plan.says (worldOf G) (· = out) hb)) (H : HeapRow F) :
    CSpecOf General.units (worldOf G) (Says (worldOf G) (· = out)) :=
  F.c_run_heap (heapLib_worldOf G) H

/-- **The C conjunct of `CanonStatement`** (its third conjunct),
for `canon` and `labOf`: for every graph of 1 to `nMax` vertices, from
the `canonio` row's derivations' facts on it, in the world `worldOf G`
with the plan `Plan.says (worldOf G) (· = outOf (labOf n G) (canon n G))`,
and a `HeapRow` for them. -/
theorem canonIO_of (canon : (n : Nat) → Graph n → Graph n) (labOf : (n : Nat) → Graph n → Perm n)
    (F : ∀ n, 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      GBase General.units (worldOf G) (Plan.says (worldOf G) (· = outOf (labOf n G) (canon n G)) (outOf_bytes _ _)))
    (H : ∀ n h₁ h₂ G, HeapRow (F n h₁ h₂ G)) :
    ∀ n, 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      CSpecOf General.units (worldOf G) (Says (worldOf G) (· = outOf (labOf n G) (canon n G))) :=
  fun n h₁ h₂ G => canon_c_run _ (F n h₁ h₂ G) (H n h₁ h₂ G)

/-- **`CanonStatement` from its first two conjuncts and the `canonio`
row's facts**: `canonIO_of` is its third conjunct exactly. -/
theorem canonStatement_of (canon : (n : Nat) → Graph n → Graph n) (labOf : (n : Nat) → Graph n → Perm n)
    (hiso : ∀ (n : Nat) (G H : Graph n), canon n G = canon n H ↔ Iso G H)
    (hrel : ∀ (n : Nat) (G : Graph n), canon n G = G.relabel (labOf n G))
    (F : ∀ n, 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      GBase General.units (worldOf G) (Plan.says (worldOf G) (· = outOf (labOf n G) (canon n G)) (outOf_bytes _ _)))
    (H : ∀ n h₁ h₂ G, HeapRow (F n h₁ h₂ G)) : CanonStatement :=
  ⟨canon, labOf, hiso, hrel, canonIO_of canon labOf F H⟩

end TrackerTheorems.Top
