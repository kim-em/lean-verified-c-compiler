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
path (`HeapRow`). The room is not a fact of every waiting state of the
derivation: with the image area covering every address, or after a call
in whose stack covers the address space, or after earlier placements
that leave no gap, no allocation can be placed, and the derivation must
still classify that wait as a wait. So `Wt` carries only the shape of the
wait (`HeapRow.wt`), and the room is asked only where
`GBase.exec_of_respond` asks for a response: at the grid symbols, with
the empty image area, at a state with `Good` and the row's trace property
`Zt` (`HeapRow.room`). `Zt` holds at the call in that path starts from
(`HeapRow.zt₀`), is kept by the program's steps (`HeapRow.zt_step`) and
by the responses to calls of functions other than `malloc`
(`HeapRow.zt_ret`), and the room's own response keeps it
(`MallocRoom`): with it a row records how its path placed earlier blocks.
From these, `GBase.genHeap` gives the row's facts (`GFacts`), and
`GBase.c_run_heap` its full description.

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
`malloc` and `free`**: a call of one of them, at any position its return
fills, with the arguments and result type of its prototype, and for
`free` the argument null or a live heap block's address (`FreeW`). -/
def HeapW (c : State × List Event) : Prop := PutWx c ∨ GetWx c ∨ MallocW c ∨ FreeW c

/-- They are pending in calls of the world's library (`GBase.wt_callW`). -/
theorem heapW_callW {W : World} (hl : HeapLib W) {c : State × List Event} (h : HeapW c) : CallW W c := by
  rcases h with h | h | h | h
  · exact libWait_callW (fn := .putchar) hl.1 h
  · exact libWait_callW (fn := .getchar) hl.2.1 h
  · exact libWait_callW (fn := .malloc) hl.2.2.1 h
  · exact libWait_callW (fn := .free) hl.2.2.2 h

/-- A call of no `malloc`: the shape of the trace at the other waits. -/
theorem trace_of_notMalloc {c : State × List Event} (h : PutWx c ∨ GetWx c ∨ FreeW c) :
    ∃ p f args sp, c.2 = p ++ [.extCall f args sp] ∧ f ≠ "malloc" := by
  rcases h with ⟨-, p, args, sp, h⟩ | ⟨-, p, args, sp, h⟩ | ⟨-, p, args, sp, h⟩ <;>
    exact ⟨p, _, args, sp, h, by decide⟩

variable {units : List Ast.Program} {W : World} {R : Plan W}

/-- **What a row that waits only in `HeapW` gives for its execution**:
its waits are `HeapW` (`wt`), and room at each `malloc` wait of the path
`GBase.exec_of_respond` takes (`room`: at the grid symbols, with the
empty image area, with `Good` and the row's trace property `Zt`), where
`Zt` holds from the start (`zt₀`), is kept by program steps (`zt_step`)
and by the responses to the other calls (`zt_ret`). -/
structure HeapRow (F : GBase units W R) where
  wt : ∀ os, UnitOpts os units → ∀ syms A c, F.Wt os syms A c → HeapW c
  Zt : List Compile.Opts → List Event → Prop
  zt₀ : ∀ os, UnitOpts os units → Zt os [.callIn (gridSyms (linkOf units os) "main") [] [] 0 0]
  zt_step : ∀ os, UnitOpts os units → ∀ c l c', Zt os c.2 → (∀ stk m, c.1 ≠ .wait stk m) →
    (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step c l c' →
      Zt os c'.2
  zt_ret : ∀ os, UnitOpts os units → ∀ p f args sp r ops, f ≠ "malloc" → Zt os (p ++ [.extCall f args sp]) →
    Zt os (p ++ [.extCall f args sp] ++ [.extRet r ops])
  room : ∀ os, UnitOpts os units → ∀ c, F.Wt os (gridSyms (linkOf units os)) (fun _ => False) c → Good c →
    Zt os c.2 → MallocW c →
      MallocRoom (Zt os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False) c

/-- The size of `int` in a link of the tracker (x86-64 Linux). -/
theorem linkOf_int (os : List Compile.Opts) (es : Array EnumInfo) :
    scalarSize (linkOf units os).target es (.int .int) = some 4 := rfl

/-- **The facts of a row that waits only in `HeapW`**: its derivations'
facts, and the execution of `realizable` from the responses of
`putWx_good`, `getWx_good`, `mallocWx_good` (with the room of
`HeapRow.room`) and `freeWx_good`, along the path of the trace property
`HeapRow.Zt` (`GBase.exec_of_respond`). -/
def GBase.genHeap (F : GBase units W R) (hl : HeapLib W) (H : HeapRow F) : GFacts units W R where
  toGBase := F
  exec os ho := F.exec_of_respond os ho (fun c => H.Zt os c.2) (H.zt₀ os ho)
    (fun c hw hg hz => by
      have hh := H.wt os ho _ _ c hw
      have hsz := linkOf_int (units := units) os
      have hother : PutWx c ∨ GetWx c ∨ FreeW c →
          ∃ l c', (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step
            c l c' ∧ ¬ (c' = c ∧ l = none) ∧
            ¬ (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).envBad c' ∧
            Good c' ∧ H.Zt os c'.2 := fun ho' => by
        obtain ⟨p, f, args, sp, hp, hf⟩ := trace_of_notMalloc ho'
        obtain ⟨r, ops, c', hs, he, hg'⟩ : ∃ r ops c',
            (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).step
              c (some (.extRet r ops)) c' ∧
            ¬ (openLTS (linkOf units os) (envOf W (linkOf units os) (gridSyms (linkOf units os)) fun _ => False)).envBad
              c' ∧ Good c' := by
          rcases ho' with h | h | h
          · exact putWx_good (envOf_putchar hl.1) hsz h hg
          · exact getWx_good (envOf_getchar hl.2.1) hsz h hg
          · exact freeWx_good (envOf_free hl.2.2.2) h hg
        refine ⟨_, c', hs, by simp, he, hg', ?_⟩
        rw [hs.2, hp]
        exact H.zt_ret os ho p f args sp r ops hf (hp ▸ hz)
      rcases hh with h | h | h | h
      · exact hother (.inl h)
      · exact hother (.inr (.inl h))
      · obtain ⟨r, ops, c', hs, he, hg', hz'⟩ :=
          mallocWx_good (envOf_malloc hl.2.2.1) h (H.room os ho c hw hg hz h) hg
        exact ⟨_, c', hs, by simp, he, hg', hz'⟩
      · exact hother (.inr (.inr h)))
    fun c l c' hz hnw hs => H.zt_step os ho c l c' hz hnw hs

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
`Says (worldOf G) (· = out)`: every behaviour writes a prefix of `out`,
and `out` itself when `main` returns with no failed output call
(`Common.Says`), from its derivations' facts in the world `worldOf G`
with the plan `Plan.says`, and a `HeapRow` for them. -/
theorem canon_c_run {n : Nat} {G : Graph n} {out : List Char} (hb : ∃ T, (· = out) T ∧ Bytes T)
    (F : GBase General.units (worldOf G) (Plan.says (worldOf G) (· = out) hb)) (H : HeapRow F) :
    CSpecOf General.units (worldOf G) (Says (worldOf G) (· = out)) :=
  F.c_run_heap (heapLib_worldOf G) H

/-- **The C conjunct of `CanonStatement`** (`LvccNautyProofs.IOConjunct`),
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

end TrackerTheorems.Top
