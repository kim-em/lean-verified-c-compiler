/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftBody
import TrackerTheorems.Heapsort.HeapMem
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Lvalue

/-!
# Reading `heap[k]`

In an activation of unit `u`, `program`, in which `heap` resolves to
the block `bh` holding the records `a` (`HeapHolds`), for an index
expression `k` of value `j < 5000`:

* `ptrVal_heapAdd`: `heap + k`, the decay of `heap` (C17 6.3.2.1p3; it
  checks its 40000 bytes at the alignment 4 of `struct rec`) moved `j`
  elements of 8 bytes on (6.5.6p8), is the pointer `8 j` bytes into
  `bh`;
* `locVal_heapE`: `heap[k]` designates the record there (6.5.2.1p2,
  6.5.3.2p4);
* `locVal_keyH`, `locVal_serialH`: its members `key` and `serial` are
  at `8 j` and `8 j + 4` (6.5.2.3p3; `struct rec`'s layout, entry 10 of
  the unit's composites, 6.7.2.1p15);
* `volFree_keyH`: no member of an element of `heap` is `volatile`,
  whatever the index (neither `heap`'s declaration nor `struct rec`'s
  members are);
* `pureVal_keyE`: `heap[k].key` reads `(a j).1` (6.3.2.1p2).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **What a read of `heap[k]` assumes of the link and activation**:
the x86-64 Linux target, the activation's unit `program` (its
composites too), `heap` resolving to `bh`. -/
structure HeapCtx (X : Ctx) (bh : BlockId) : Prop where
  target : X.L.target = Target.x86_64_linux
  unit : X.L.units[X.act.unit]? = some program
  comps : X.L.comps X.act.unit = program.composites
  resolve : X.L.resolve X.act.unit "heap" = some bh

theorem HeapCtx.prog {X : Ctx} {bh : BlockId} (h : HeapCtx X bh) : X.L.prog X.act.unit = program := by
  simp [Linked.prog, h.unit]

/-- `struct rec`'s member `key`. -/
def recKey : Member := (memberOf program.composites 10 0).get!
/-- `struct rec`'s member `serial`. -/
def recSerial : Member := (memberOf program.composites 10 1).get!

theorem memberOf_rec0 : memberOf program.composites 10 0 = some recKey := by rfl
theorem memberOf_rec1 : memberOf program.composites 10 1 = some recSerial := by rfl
theorem rec0_offset : recKey.offset = 0 := by rfl
theorem rec1_offset : recSerial.offset = 4 := by rfl
theorem compSize_rec : compSize program.composites 10 = some 8 := by rfl

section
variable {X : Ctx} {bh : BlockId} {M : Mem} {a : Arr} (hX : HeapCtx X bh) (hH : HeapHolds bh M a)
include hX

/-- The extent the decay of `heap` checks: its 40000 bytes, at the
alignment 4 of `struct rec`. -/
theorem decayExtent_heap (l : SrcPos) :
    decayExtent X.L X.act M (.mk (.var (.global "heap" none)) tHeap .lvalue l) = (40000, 4) := by
  rw [decayExtent_arrayVar rfl, hX.prog, hX.target]
  rfl

include hH

/-- **`heap`**, decayed: the start of its block. -/
theorem ptrVal_heapD (l₀ l₁ : SrcPos) :
    ptrVal X M (.mk (.conv .arrayDecay (.mk (.var (.global "heap" none)) tHeap .lvalue l₀) false false [])
      tPRec .rvalue l₁) = some (.blk bh 0) := by
  obtain ⟨blk, hb, hok, -⟩ := hH
  refine ptrVal_decay rfl hX.resolve hb ?_
  show DecayOK blk (decayExtent X.L X.act M _).1 (decayExtent X.L X.act M _).2
  rw [decayExtent_heap hX]
  exact ⟨hok.alive, hok.isObject, by rw [hok.size]; decide, by rw [hok.align]; decide⟩

variable {k : Ast.Expr} {j : Nat} (hk : pureVal X M k = some (j : Int))
include hk

/-- **`heap + k`**, for `k`'s value `j ≤ 5000`: `8 j` bytes into the
heap's block. -/
theorem ptrVal_heapAdd (hj : j ≤ 5000) (l : List SrcPos) :
    ptrVal X M (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "heap" none)) tHeap .lvalue l[0]!) false false [])
      tPRec .rvalue l[1]!) k 8 false) tPRec .rvalue l[2]!) = some (.blk bh (8 * j)) := by
  have hH' := hH
  obtain ⟨blk, hb, hok, -⟩ := hH'
  rw [ptrVal_ptrAdd (ptrVal_heapD hX hH l[0]! l[1]!) hk hb hok.alive hok.isObject (by omega) (by omega)
    (by rw [hok.size]; omega)]
  congr 2; omega

/-- **`heap[k]`'s location**, for `j ≤ 5000`. -/
theorem locVal_heapE (hj : j ≤ 5000) (l : List SrcPos) : locVal X M (heapE k l) = some (.blk bh (8 * j)) := by
  rw [heapE, locVal_deref, ptrVal_heapAdd hX hH hk hj]

/-- **`heap[k].key`'s location**, for `j < 5000`. -/
theorem locVal_keyH (hj : j < 5000) (l : List SrcPos) (t : QualType) (l' : SrcPos) :
    locVal X M (.mk (.member (heapE k l) 10 0) t .lvalue l') = some (.blk bh (8 * j)) := by
  have hH' := hH
  obtain ⟨blk, hb, hok, -⟩ := hH'
  rw [locVal_member, locVal_heapE hX hH hk (by omega)]
  have := memberPtr_blk (X := X) (m := M) (off := 8 * j) (c := 10) (i := 0) (sz := 8) (mb := recKey) (by rw [hX.comps]; rfl)
    (by rw [hX.comps]; rfl) (by rw [rec0_offset]; decide) hb hok.alive hok.isObject (by rw [hok.size]; omega)
  rw [rec0_offset, Nat.add_zero] at this
  exact this

/-- **`heap[k].serial`'s location**, for `j < 5000`. -/
theorem locVal_serialH (hj : j < 5000) (l : List SrcPos) (t : QualType) (l' : SrcPos) :
    locVal X M (.mk (.member (heapE k l) 10 1) t .lvalue l') = some (.blk bh (8 * j + 4)) := by
  have hH' := hH
  obtain ⟨blk, hb, hok, -⟩ := hH'
  rw [locVal_member, locVal_heapE hX hH hk (by omega)]
  have := memberPtr_blk (X := X) (m := M) (off := 8 * j) (c := 10) (i := 1) (sz := 8) (mb := recSerial) (by rw [hX.comps]; rfl)
    (by rw [hX.comps]; rfl) (by rw [rec1_offset]; decide) hb hok.alive hok.isObject (by rw [hok.size]; omega)
  rw [rec1_offset] at this
  exact this
end

/-- **No member of an element of `heap` is `volatile`**, whatever the
index expression. -/
theorem volFree_memberH {X : Ctx} {bh : BlockId} (hX : HeapCtx X bh) (k : Ast.Expr) (l : List SrcPos) {i : Nat}
    (hi : i < 2) (t : QualType) (l' : SrcPos) :
    volFree X (.mk (.member (heapE k l) 10 i) t .lvalue l') = true := by
  have hu := hX.unit
  have hc := hX.comps
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [volFree, namedObj, ptrObj, pendAcc, hu, hc]
    cases constOff X.L.target false k <;>
      simp (config := { decide := true }) [natIdx, subscriptObj, Option.map, program, QualType.quals] <;> rfl

/-- **`heap[k].key`**, for `k`'s value `j < 5000`: the key of record `j`. -/
theorem pureVal_keyE {X : Ctx} {bh : BlockId} {M : Mem} {a : Arr} (hX : HeapCtx X bh) (hH : HeapHolds bh M a)
    {k : Ast.Expr} {j : Nat} (hk : pureVal X M k = some (j : Int)) (hj : j < 5000) (hfit : (a j).1 < 2 ^ 32)
    (l : List SrcPos) : pureVal X M (keyE k l) = some ((a j).1 : Int) := by
  rw [keyE, pureVal_memberInt rfl (volFree_memberH hX k l (by decide) _ _) (locVal_keyH hX hH hk hj l _ _)
    (show accessOf X.L.target tUInt = some (.int 4 false, 4) by rw [hX.target]; rfl), hH.key hj hfit]

end TrackerTheorems.Heapsort
