/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Facts
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.Internal

/-!
# The frame of a call of `hanoi`

What `hanoi`'s proof assumes of its link (`Link`: the unit defines
`hanoi`, and `moves`, `check` and `hanoi` are three blocks below `N`)
and of the memory at a call (`Pre`, as for `fib`: a consistent placement
with the live blocks below the stack slot `X`); its four parameters
(`hP`), each pushed as a fresh `int` block (`push1`, `hEntry`) at the
next slot of four bytes (`Slot`); its activation (`hAct`); and its
parameter binding (`bindParams_hanoi`, `bindParams_hanoi_inv`).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `hanoi`'s parameters, `n`, `from`, `to` and `via`. -/
def hP (i : Nat) : Param := hanoiBody.params[i]!

theorem hanoiBody_params' : hanoiBody.params.toList = [hP 0, hP 1, hP 2, hP 3] := by rfl

theorem hP_type : ∀ i, i < 4 → (hP i).var.type = tInt
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem hP_incoming : ∀ i, i < 4 → (hP i).incoming = tInt
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem hP_align : ∀ i, i < 4 → (hP i).var.align = 4
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem hP_name0 : (hP 0).var.name = "n" := by rfl
theorem hP_name1 : (hP 1).var.name = "from" := by rfl
theorem hP_name2 : (hP 2).var.name = "to" := by rfl
theorem hP_name3 : (hP 3).var.name = "via" := by rfl

theorem hanoiDecl_type : hanoiDecl.type = hanoiFty := by rfl
theorem hanoiDecl_variadic : hanoiDecl.type.variadic = false := by rfl
theorem hanoiBody_hasVolParam : hasVolParam hanoiBody = false := by rfl
theorem hanoiDecl_noreturn (L : Linked) : ¬ L.NoreturnFn hanoiDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show hanoiDecl.noreturn = false by rfl, show hanoiDecl.linkage = .internal by rfl] at h

/-- `hanoi`'s activation, its parameters in the blocks `b` to `b + 3`. -/
abbrev hAct (u : Nat) (b : BlockId) : Act :=
  ((((Act.start u hanoiDecl hanoiBody).bind "n" b).bind "from" (b + 1)).bind "to" (b + 2)).bind "via" (b + 3)

/-- An `int` parameter pushed: a block of declared type `ty` allocated
at the next block, holding the bytes of `x`. -/
abbrev push1 (ty : DeclTy) (m : Mem) (x : Int) : Mem := storeMem (m.alloc 4 4 ty (.object true) .unit false).1 m.next 4 x

/-- The memory at `hanoi`'s entry from `m`, its four parameters pushed,
each of declared type `ty` (`Linked.declTy` of `int` in `hanoi`'s unit,
as `BindParams` gives it). -/
abbrev hEntry (ty : DeclTy) (m : Mem) (x₀ x₁ x₂ x₃ : Int) : Mem :=
  push1 ty (push1 ty (push1 ty (push1 ty m x₀) x₁) x₂) x₃

variable {ty : DeclTy}

/-- The blocks of `hanoi`'s parameters, for a call from `m`. -/
abbrev hBlocks (m : Mem) : List BlockId := [m.next, m.next + 1, m.next + 2, m.next + 3]

theorem push1_next (m : Mem) (x : Int) : (push1 ty m x).next = m.next + 1 := by
  simp [push1, storeMem_next, alloc_next]

theorem push1_blocks_ne {m : Mem} {b : BlockId} (hb : b ≠ m.next) (x : Int) : (push1 ty m x).blocks b = m.blocks b := by
  simp [push1, storeMem_blocks_ne hb, alloc_blocks_ne hb]

theorem push1_cellVal_ne {m : Mem} {b : BlockId} (hb : b ≠ m.next) (x : Int) (n : Nat) (s : Bool) (al : Nat) :
    cellVal (push1 ty m x) b n s al = cellVal m b n s al := by
  simp only [cellVal, push1_blocks_ne hb]

theorem push1_cellAt (m : Mem) (hvty : tyVolFree ty = true) (hty : tyConstFree ty = true) :
    CellAt (m.alloc 4 4 ty (.object true) .unit false).1 m.next 4 4 :=
  cellAt_alloc (by decide) (by decide) (by decide) (by decide) hvty hty

theorem push1_cell (m : Mem) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) (hvty : tyVolFree ty = true)
    (hty : tyConstFree ty = true) :
    cellVal (push1 ty m x) m.next 4 true 4 = some x := by
  rw [push1, cellVal_storeMem' (push1_cellAt (ty := ty) m hvty hty), wrapInt_signed (by simpa using h0) (by simpa using h1) (by decide)]

theorem hEntry_next (m : Mem) (x₀ x₁ x₂ x₃ : Int) : (hEntry ty m x₀ x₁ x₂ x₃).next = m.next + 4 := by
  simp only [hEntry, push1_next]

theorem hEntry_cell {m : Mem} {x₀ x₁ x₂ x₃ : Int} (h : ∀ x ∈ [x₀, x₁, x₂, x₃], -2 ^ 31 ≤ x ∧ x < 2 ^ 31)
    (hvty : tyVolFree ty = true := by exact tyVolFree_declared rfl rfl)
    (hty : tyConstFree ty = true := by exact tyConstFree_declared rfl rfl) :
    cellVal (hEntry ty m x₀ x₁ x₂ x₃) m.next 4 true 4 = some x₀ ∧
      cellVal (hEntry ty m x₀ x₁ x₂ x₃) (m.next + 1) 4 true 4 = some x₁ ∧
      cellVal (hEntry ty m x₀ x₁ x₂ x₃) (m.next + 2) 4 true 4 = some x₂ ∧
      cellVal (hEntry ty m x₀ x₁ x₂ x₃) (m.next + 3) 4 true 4 = some x₃ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩⟩ := h
  have n1 := push1_next (ty := ty) m x₀
  have n2 := push1_next (ty := ty) (push1 ty m x₀) x₁
  have n3 := push1_next (ty := ty) (push1 ty (push1 ty m x₀) x₁) x₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hEntry, push1_cellVal_ne (by bomega), push1_cellVal_ne (by bomega), push1_cellVal_ne (by bomega),
      push1_cell m a0 a1 hvty hty]
  · rw [hEntry, push1_cellVal_ne (by bomega), push1_cellVal_ne (by bomega), show m.next + 1 = (push1 ty m x₀).next by
      bomega, push1_cell _ b0 b1 hvty hty]
  · rw [hEntry, push1_cellVal_ne (by bomega), show m.next + 2 = (push1 ty (push1 ty m x₀) x₁).next by bomega,
      push1_cell _ c0 c1 hvty hty]
  · rw [hEntry, show m.next + 3 = (push1 ty (push1 ty (push1 ty m x₀) x₁) x₂).next by bomega, push1_cell _ d0 d1 hvty hty]

theorem hEntry_blocks_lt {m : Mem} {b : BlockId} (hb : b < m.next) (x₀ x₁ x₂ x₃ : Int) :
    (hEntry ty m x₀ x₁ x₂ x₃).blocks b = m.blocks b := by
  have n1 := push1_next (ty := ty) m x₀
  have n2 := push1_next (ty := ty) (push1 ty m x₀) x₁
  have n3 := push1_next (ty := ty) (push1 ty (push1 ty m x₀) x₁) x₂
  rw [hEntry, push1_blocks_ne (by bomega), push1_blocks_ne (by bomega), push1_blocks_ne (by bomega),
    push1_blocks_ne (by bomega)]

theorem hEntry_cellVal_lt {m : Mem} {b : BlockId} (hb : b < m.next) (x₀ x₁ x₂ x₃ : Int) (n : Nat) (s : Bool)
    (al : Nat) : cellVal (hEntry ty m x₀ x₁ x₂ x₃) b n s al = cellVal m b n s al := by
  simp only [cellVal, hEntry_blocks_lt hb]

/-- The entry memory is `m` with four blocks pushed at `m.next` on (`Pushed`; that they are fresh is the caller's invariant, `Pre.fresh`). -/
theorem hEntry_pushed (m : Mem) (x₀ x₁ x₂ x₃ : Int) : Pushed m (hEntry ty m x₀ x₁ x₂ x₃) 4 :=
  ((((Pushed.refl m).push 4 4 ty (.object true) 4 x₀).push 4 4 ty (.object true) 4 x₁).push 4 4 ty (.object true) 4
    x₂).push 4 4 ty (.object true) 4 x₃

theorem hBlocks_eq (m : Mem) : hBlocks m = List.range' m.next 4 := by
  simp [List.range'_succ]

/-! ### The x86-64 layout of the parameters -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

omit hT in
theorem paramAlloc_hP (a : Act) (m : Mem) {i : Nat} (hi : i < 4) :
    paramAlloc L a m (hP i) 4 = m.alloc 4 4 (L.declTy a.unit tInt) (.object true) .unit false := by
  simp only [paramAlloc, hP_type i hi, hP_align i hi]

theorem entryVal_hP {es : Array EnumInfo} {i : Nat} (hi : i < 4) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    entryVal L.target es (hP i).incoming.ty (hP i).var.type.ty (.int x) = .int x := by
  rw [hP_incoming i hi, hP_type i hi]
  show Val.int (convInt L.target .int x) = _
  rw [convInt_int hT h0 h1]

theorem bindParams_step {a : Act} {u : Nat} {m : Mem} {i : Nat} (hi : i < 4) (hu : a.unit = u) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31)
    {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem} {bs : List BlockId}
    (hpl : ∃ pl, Consistent (m.alloc 4 4 (L.declTy u tInt) (.object true) .unit false).1 pl)
    (hrest : BindParams L (a.bind (hP i).var.name m.next) (push1 (L.declTy u tInt) m x) ps vs a' m' bs) :
    BindParams L a m (hP i :: ps) (.int x :: vs) a' m' (m.next :: bs) :=
  bindParams_cons_int_exists (by rw [hP_type i hi]; exact size_int hT) (by rw [hP_type i hi]; exact access_int hT)
    (entryVal_hP hT hi h0 h1) (by rw [paramAlloc_hP a m hi]; exact push1_cellAt m (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl))
    (by rw [paramAlloc_hP a m hi, hu]; exact hpl) (by rw [paramAlloc_hP a m hi, hu]; exact hrest)

theorem bindParams_step_inv {a : Act} {u : Nat} {m : Mem} {i : Nat} (hi : i < 4) (hu : a.unit = u) {x : Int} (h0 : -2 ^ 31 ≤ x)
    (h1 : x < 2 ^ 31) {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : BindParams L a m (hP i :: ps) (.int x :: vs) a' m' bs) :
    ∃ bs', bs = m.next :: bs' ∧ BindParams L (a.bind (hP i).var.name m.next) (push1 (L.declTy u tInt) m x) ps vs a' m' bs' := by
  have := bindParams_cons_int h (by rw [hP_type i hi]; exact size_int hT) (by rw [hP_type i hi]; exact access_int hT)
    (entryVal_hP hT hi h0 h1) (by rw [paramAlloc_hP a m hi]; exact push1_cellAt m (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl))
  rwa [paramAlloc_hP a m hi, hu] at this
end

/-! ### Stack slots -/

/-- **A memory placed with its live blocks below the slot `X`**, the
next block's alignment dividing `X`. -/
structure Slot (m : Mem) (pl : BlockId → Nat) (X : Nat) : Prop where
  cons : Consistent m pl
  fresh : VerifiedCC.Logic.Mem.Fresh m
  clocked : Clocked m
  below : Below m pl X
  consBelow : ConsBelow m m.next
  align : X % 4 = 0
  pos : 0 < X

section
variable {m : Mem} {pl : BlockId → Nat} {X : Nat}

theorem Slot.alloc (h : Slot m pl X) :
    Consistent (m.alloc 4 4 ty (.object true) .unit false).1 (plAt m pl X) ∧
      Below (m.alloc 4 4 ty (.object true) .unit false).1 (plAt m pl X) (X + 4) :=
  consistent_allocAt h.cons h.fresh h.clocked h.below h.consBelow (Nat.le_refl _) h.align h.pos (by decide)

theorem Slot.push (h : Slot m pl X) (ty : DeclTy) (x : Int) : Slot (push1 ty m x) (plAt m pl X) (X + 4) where
  cons := consistent_storeMem (h.alloc (ty := ty)).1 _ _ _
  fresh := fresh_storeMem (fresh_alloc h.fresh) _ _ _
  clocked := clocked_storeMem (clocked_alloc h.clocked) _ _ _
  below := below_storeMem (h.alloc (ty := ty)).2 _ _ _
  consBelow := (consBelow_storeMem (consBelow_alloc h.consBelow) _ _ _).mono (by rw [push1_next]; bomega)
  align := by have := h.align; omega
  pos := by omega

/-- The entry memory's slot, sixteen bytes on, its placement agreeing
with `pl` below `m.next`. -/
theorem Slot.entry (h : Slot m pl X) (ty : DeclTy) (x₀ x₁ x₂ x₃ : Int) :
    ∃ pl', Slot (hEntry ty m x₀ x₁ x₂ x₃) pl' (X + 16) ∧ ∀ b, b < m.next → pl' b = pl b := by
  have n1 := push1_next (ty := ty) m x₀
  have n2 := push1_next (ty := ty) (push1 ty m x₀) x₁
  have n3 := push1_next (ty := ty) (push1 ty (push1 ty m x₀) x₁) x₂
  refine ⟨_, (((h.push ty x₀).push ty x₁).push ty x₂).push ty x₃, fun b hlt => ?_⟩
  simp only [plAt, n1, n2, n3, show b ≠ m.next + 1 + 1 + 1 by bomega, show b ≠ m.next + 1 + 1 by bomega,
    show b ≠ m.next + 1 by bomega, show b ≠ m.next by bomega, ↓reduceIte]

end

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

/-- **`hanoi`'s parameters bound**: four fresh `int` blocks, at the
next blocks. -/
theorem bindParams_hanoi {m : Mem} {pl : BlockId → Nat} {X : Nat} (hs : Slot m pl X) {x₀ x₁ x₂ x₃ : Int}
    (h : ∀ x ∈ [x₀, x₁, x₂, x₃], -2 ^ 31 ≤ x ∧ x < 2 ^ 31) :
    BindParams L (Act.start u hanoiDecl hanoiBody) m hanoiBody.params.toList [.int x₀, .int x₁, .int x₂, .int x₃]
      (hAct u m.next) (hEntry (L.declTy u tInt) m x₀ x₁ x₂ x₃) (hBlocks m) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩⟩ := h
  have n1 := push1_next (ty := L.declTy u tInt) m x₀
  have n2 := push1_next (ty := L.declTy u tInt) (push1 (L.declTy u tInt) m x₀) x₁
  have n3 := push1_next (ty := L.declTy u tInt) (push1 (L.declTy u tInt) (push1 (L.declTy u tInt) m x₀) x₁) x₂
  have hs1 := hs.push (L.declTy u tInt) x₀
  have hs2 := hs1.push (L.declTy u tInt) x₁
  have hs3 := hs2.push (L.declTy u tInt) x₂
  rw [hanoiBody_params']
  refine bindParams_step hT (u := u) (by decide) rfl a0 a1 ⟨_, hs.alloc.1⟩ ?_
  rw [show m.next + 1 = (push1 (L.declTy u tInt) m x₀).next by bomega]
  refine bindParams_step hT (u := u) (by decide) rfl b0 b1 ⟨_, hs1.alloc.1⟩ ?_
  rw [show m.next + 2 = (push1 (L.declTy u tInt) (push1 (L.declTy u tInt) m x₀) x₁).next by bomega]
  refine bindParams_step hT (u := u) (by decide) rfl c0 c1 ⟨_, hs2.alloc.1⟩ ?_
  rw [show m.next + 3 = (push1 (L.declTy u tInt) (push1 (L.declTy u tInt) (push1 (L.declTy u tInt) m x₀) x₁) x₂).next by bomega]
  refine bindParams_step hT (u := u) (by decide) rfl d0 d1 ⟨_, hs3.alloc.1⟩ ?_
  rw [hP_name0, hP_name1, hP_name2, hP_name3, n3, n2, n1]
  exact .nil

theorem bindParams_hanoi_inv {m : Mem} {x₀ x₁ x₂ x₃ : Int} (h : ∀ x ∈ [x₀, x₁, x₂, x₃], -2 ^ 31 ≤ x ∧ x < 2 ^ 31)
    {a' : Act} {m' : Mem} {bs : List BlockId}
    (hb : BindParams L (Act.start u hanoiDecl hanoiBody) m hanoiBody.params.toList
      [.int x₀, .int x₁, .int x₂, .int x₃] a' m' bs) :
    bs = hBlocks m ∧ a' = hAct u m.next ∧ m' = hEntry (L.declTy u tInt) m x₀ x₁ x₂ x₃ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩⟩ := h
  have n1 := push1_next (ty := L.declTy u tInt) m x₀
  have n2 := push1_next (ty := L.declTy u tInt) (push1 (L.declTy u tInt) m x₀) x₁
  have n3 := push1_next (ty := L.declTy u tInt) (push1 (L.declTy u tInt) (push1 (L.declTy u tInt) m x₀) x₁) x₂
  rw [hanoiBody_params'] at hb
  obtain ⟨bs₁, rfl, hb₁⟩ := bindParams_step_inv hT (u := u) (i := 0) (by decide) rfl a0 a1 hb
  obtain ⟨bs₂, rfl, hb₂⟩ := bindParams_step_inv hT (u := u) (i := 1) (by decide) rfl b0 b1 hb₁
  obtain ⟨bs₃, rfl, hb₃⟩ := bindParams_step_inv hT (u := u) (i := 2) (by decide) rfl c0 c1 hb₂
  obtain ⟨bs₄, rfl, hb₄⟩ := bindParams_step_inv hT (u := u) (i := 3) (by decide) rfl d0 d1 hb₃
  cases hb₄
  simp [hP_name0, hP_name1, hP_name2, hP_name3, n1, n2, n3]
end

/-! ### The link and the memory at a call -/

/-- What the proof of `hanoi` assumes of the link: unit `u` is the
program and defines `hanoi`, whose block is `bh`; `moves` and `check`
are the blocks `bm` and `bk`; the unit's globals are below `N`. -/
structure Link (L : Linked) (u : Nat) (bh bm bk N : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[u]? = some program
  defn : L.funDefIn u "hanoi" = some (hanoiDecl, hanoiBody)
  compat : L.CompatTy u u (.function hanoiDecl.type) (.function hanoiFty)
  argCompat : L.CompatTy u u (.int .int) (.int .int)
  resolve : L.resolve u "hanoi" = some bh
  rMoves : L.resolve u "moves" = some bm
  rCheck : L.resolve u "check" = some bk
  mk_ne : bm ≠ bk
  hm_ne : bh ≠ bm
  hk_ne : bh ≠ bk
  globals : ∀ s b, L.resolve u s = some b → b < N

/-- **The memory at a call of `hanoi`**, placed by `pl` with the live
blocks below `X`. -/
structure Pre (u bh N : Nat) (m : Mem) (pl : BlockId → Nat) (X : Nat) : Prop where
  cons : Consistent m pl
  fresh : VerifiedCC.Logic.Mem.Fresh m
  clocked : Clocked m
  below : Below m pl X
  consBelow : ConsBelow m m.next
  hN : N ≤ m.next
  fblk : ∃ blk, m.blocks bh = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "hanoi"
  bhN : bh < N
  align : X % 16 = 0
  pos : 0 < X

theorem Pre.slot {u bh N : Nat} {m : Mem} {pl : BlockId → Nat} {X : Nat} (h : Pre u bh N m pl X) : Slot m pl X where
  cons := h.cons
  fresh := h.fresh
  clocked := h.clocked
  below := h.below
  consBelow := h.consBelow
  align := by have := h.align; omega
  pos := h.pos

/-! ### The activation's variables -/

section
variable {L : Linked} {u bh bm bk N : Nat} {b : BlockId}

theorem hAct_unit : (hAct u b).unit = u := rfl

theorem ref_n : refBlock ⟨L, hAct u b⟩ (.local "n") = some b := by simp [refBlock, Act.bind]
theorem ref_from : refBlock ⟨L, hAct u b⟩ (.local "from") = some (b + 1) := by simp [refBlock, Act.bind]
theorem ref_to : refBlock ⟨L, hAct u b⟩ (.local "to") = some (b + 2) := by simp [refBlock, Act.bind]
theorem ref_via : refBlock ⟨L, hAct u b⟩ (.local "via") = some (b + 3) := by simp [refBlock, Act.bind]

theorem vol_local {x : String} (hx : x = "n" ∨ x = "from" ∨ x = "to" ∨ x = "via") :
    declVol ⟨L, hAct u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem Link.ref_hanoi (hL : Link L u bh bm bk N) : refBlock ⟨L, hAct u b⟩ (.global "hanoi" none) = some bh :=
  hL.resolve
theorem Link.ref_moves (hL : Link L u bh bm bk N) : refBlock ⟨L, hAct u b⟩ (.global "moves" none) = some bm :=
  hL.rMoves
theorem Link.ref_check (hL : Link L u bh bm bk N) : refBlock ⟨L, hAct u b⟩ (.global "check" none) = some bk :=
  hL.rCheck

theorem Link.vol_static (hL : Link L u bh bm bk N) {a : Act} (ha : a.unit = u) {s : String}
    (hs : s = "moves" ∨ s = "check") : declVol ⟨L, a⟩ (.global s none) = false := by
  simp only [declVol, ha, hL.unit]
  rcases hs with rfl | rfl <;> rfl

theorem Link.bm_lt (hL : Link L u bh bm bk N) : bm < N := hL.globals _ _ hL.rMoves
theorem Link.bk_lt (hL : Link L u bh bm bk N) : bk < N := hL.globals _ _ hL.rCheck
end

end TrackerTheorems.Hanoi
