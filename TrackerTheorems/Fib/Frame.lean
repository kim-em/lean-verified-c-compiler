/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Forms
import TrackerTheorems.Logic.Stack

/-!
# The frame of a call of `fib`

What `fib`'s proof assumes of its link (`Link`) and of the memory at a
call (`Pre`: a consistent placement with the live blocks below the
stack slot `X`), and the entry memory's facts.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- What the proof of `fib` assumes of the link: unit `u` defines `fib`,
whose block is `bf`, and its globals are below `N`. -/
structure Link (L : Linked) (u : Nat) (bf N : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "fib" = some (fibDecl, fibBody)
  compat : L.CompatTy u u (.function fibDecl.type) (.function fibDecl.type)
  argCompat : L.CompatTy u u (.int .int) (.int .int)
  resolve : L.resolve u "fib" = some bf
  globals : ∀ s b, L.resolve u s = some b → b < N

/-- **The memory at a call of `fib`**, placed by `pl` with the live
blocks below `X`. -/
structure Pre (u bf N : Nat) (m : Mem) (pl : BlockId → Nat) (X : Nat) : Prop where
  cons : Consistent m pl
  fresh : VerifiedCC.Logic.Mem.Fresh m
  clocked : Clocked m
  below : Below m pl X
  consBelow : ConsBelow m m.next
  hN : N ≤ m.next
  fblk : ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "fib"
  bfN : bf < N
  align : X % 16 = 0
  pos : 0 < X

section
variable {L : Linked} {u bf N : Nat} {m : Mem} {pl : BlockId → Nat} {X : Nat}

theorem entry_next (v : Int) : (entryMem L u m v).next = m.next + 1 := by
  simp [entryMem, storeMem_next]

theorem entry_blocks_ne (v : Int) {b : BlockId} (hb : b ≠ m.next) : (entryMem L u m v).blocks b = m.blocks b := by
  simp [entryMem, storeMem_blocks_ne hb, alloc_blocks_ne hb]

theorem entry_fresh (h : VerifiedCC.Logic.Mem.Fresh m) (v : Int) : VerifiedCC.Logic.Mem.Fresh (entryMem L u m v) :=
  fresh_storeMem (fresh_alloc h) _ _ _

theorem entry_clocked (h : Clocked m) (v : Int) : Clocked (entryMem L u m v) :=
  clocked_storeMem (clocked_alloc h) _ _ _

theorem entry_consBelow (h : ConsBelow m m.next) (v : Int) : ConsBelow (entryMem L u m v) (entryMem L u m v).next :=
  (consBelow_storeMem (consBelow_alloc h) _ _ _).mono (by rw [entry_next]; omega)

theorem entry_cellAt (hT : L.target = Target.x86_64_linux) :
    CellAt (paramAlloc L (Act.start u fibDecl fibBody) m fibParam 4).1 m.next 4 4 := by
  simp only [paramAlloc, fibParam_type, fibParam_align, volRanges_int hT]
  exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyConstFree_declared rfl rfl)

theorem entry_cell (hT : L.target = Target.x86_64_linux) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    cellVal (entryMem L u m v) m.next 4 true 4 = some v := by
  rw [entryMem, cellVal_storeMem' (entry_cellAt hT), wrapInt_signed (by simpa using h0) (by simpa using h1) (by decide)]

/-- The entry memory is placed with the parameter at `X`. -/
theorem entry_consistent (hp : Pre u bf N m pl X) (v : Int) :
    Consistent (entryMem L u m v) (plAt m pl X) ∧ Below (entryMem L u m v) (plAt m pl X) (X + 4) := by
  obtain ⟨hc, hb⟩ := consistent_allocAt (size := 4) (align := fibParam.var.align)
    (vr := volRanges L.target (L.comps (Act.start u fibDecl fibBody).unit) 4 fibParam.var.type)
    (k := .object true) (o := .unit) (rl := false)
    hp.cons hp.fresh hp.clocked hp.below hp.consBelow (Nat.le_refl _)
    (by rw [fibParam_align]; have := hp.align; omega) hp.pos (by rw [fibParam_align]; decide)
  exact ⟨consistent_storeMem hc _ _ _, below_storeMem hb _ _ _⟩

theorem entry_alloc_consistent (hp : Pre u bf N m pl X) :
    ∃ pl', Consistent (paramAlloc L (Act.start u fibDecl fibBody) m fibParam 4).1 pl' :=
  ⟨_, (consistent_allocAt (size := 4) (o := .unit) (rl := false) hp.cons hp.fresh hp.clocked hp.below hp.consBelow
    (Nat.le_refl _) (by rw [fibParam_align]; have := hp.align; omega) hp.pos (by rw [fibParam_align]; decide)).1⟩
end

end TrackerTheorems.Fib
