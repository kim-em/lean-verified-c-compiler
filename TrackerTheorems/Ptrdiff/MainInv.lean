/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.MainFacts
import TrackerTheorems.Ptrdiff.MainCall

/-!
# The memory of `main`'s loop

`MInv` says what `main`'s loop keeps of the memory: it is sound, the
blocks of `print_long`, `putchar`, `find` and `table` are live (`table`'s
holding the table), `end` (in the block `b`) holds the pointer one past
`table`'s last element, and `v` (in `b + 1`) holds `x`. A memory whose
blocks below `b + 2` are as they were keeps `MInv` (`MInv.of_low`): so
do the calls (`MInv.keepsE`, `MInv.keepsP`), the loop body's block for
`at`, its store and its free. So do a call of `putchar`'s binding of its
definition (`MInv.recordExt`) and a store to `v` (`MInv.storeV`). The
values of `table`, `end` and `table + 12` (`ptrVal_*`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s loop**, with `end` in the block `b` and `v`
in `b + 1` holding `x` (module documentation): sound, with no definition
of `putchar` fixed but one the calls may fix; the callees' and `table`'s
blocks live, below `N ≤ b`; the locals' blocks below `next`, `v`'s live
and private. -/
structure MInv (L : Linked) (E : EnvSpec) (u bt bf bp bc N : Nat) (b : BlockId) (x : Int) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PlBlocks u bp bc M
  fb : FindBlock u bf M
  tb : TableBlock bt M
  hN : N ≤ b
  next : b + 1 < M.next
  ce : ptrCellAt M b 0 8 = some (.blk bt 48 .whole)
  eblk : ∃ blk, M.blocks b = some blk ∧ blk.alive = true
  cv : cellVal M (b + 1) 4 true 4 = some x
  vblk : ∃ blk, M.blocks (b + 1) = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bt bf bp bc N : Nat} {b : BlockId} {x : Int} {M M' : Mem}

theorem ptrCellAt_of_blocks {b' : BlockId} (h : M'.blocks b' = M.blocks b') (off al : Nat) :
    ptrCellAt M' b' off al = ptrCellAt M b' off al := by
  simp only [ptrCellAt, h]

theorem cellVal_of_blocks {b' : BlockId} (h : M'.blocks b' = M.blocks b') (n : Nat) (s : Bool) (al : Nat) :
    cellVal M' b' n s al = cellVal M b' n s al := by
  simp only [cellVal, h]

/-- **`MInv` in a memory with the globals' blocks and `end`'s as they
were**, `v`'s cell and block as given. -/
theorem MInv.of_frame (h : MInv L E u bt bf bp bc N b x M) {x' : Int}
    (hg : ∀ b', b' ∈ [bt, bf, bp, bc] → M'.blocks b' = M.blocks b') (he : M'.blocks b = M.blocks b)
    (hn : M.next ≤ M'.next) (hok : MemOK M') (hext : ExtInv L E u pcFty M')
    (hcv : cellVal M' (b + 1) 4 true 4 = some x')
    (hvb : ∃ blk, M'.blocks (b + 1) = some blk ∧ blk.alive = true ∧ blk.shared = false) :
    MInv L E u bt bf bp bc N b x' M' := by
  obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := h.pb
  obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := h.fb
  obtain ⟨blk₃, hb₃, hrest⟩ := h.tb
  obtain ⟨blk₅, hb₅, ha₅⟩ := h.eblk
  exact {
    target := h.target
    ok := hok
    ext := hext
    pb := ⟨⟨blk, by rw [hg bp (by simp), hb], ha, hk⟩, blk', by rw [hg bc (by simp), hb'], ha', hk'⟩
    fb := ⟨blk₂, by rw [hg bf (by simp), hb₂], ha₂, hk₂⟩
    tb := ⟨blk₃, by rw [hg bt (by simp), hb₃], hrest⟩
    hN := h.hN
    next := Nat.lt_of_lt_of_le h.next hn
    ce := by rw [ptrCellAt_of_blocks he]; exact h.ce
    eblk := ⟨blk₅, by rw [he, hb₅], ha₅⟩
    cv := hcv
    vblk := hvb }

/-- **A memory whose blocks below `b + 2` are as they were** keeps
`MInv`, given its soundness and `ExtInv` (the globals' blocks are below
`N ≤ b`). -/
theorem MInv.of_low (h : MInv L E u bt bf bp bc N b x M) (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N)
    (hlow : ∀ c, c < b + 2 → M'.blocks c = M.blocks c) (hn : M.next ≤ M'.next) (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u bt bf bp bc N b x M' := by
  have hN := h.hN
  obtain ⟨blk₄, hb₄, ha₄, hs₄⟩ := h.vblk
  exact h.of_frame (fun b' hb' => hlow b' (by have := hlt b' hb'; bomega)) (hlow b (by bomega)) hn hok hext
    (by rw [cellVal_of_blocks (hlow (b + 1) (by bomega))]; exact h.cv)
    ⟨blk₄, by rw [hlow (b + 1) (by bomega), hb₄], ha₄, hs₄⟩

/-- A call that may call the environment (`print_long`) keeps `MInv`. -/
theorem MInv.keepsE (h : MInv L E u bt bf bp bc N b x M) (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N)
    (hk : KeepsE M M') (hok : MemOK M') (hext : ExtInv L E u pcFty M') : MInv L E u bt bf bp bc N b x M' :=
  h.of_low hlt (fun c hc => by
    unfold KeepsE at hk; exact hk.old c (by have := h.next; bomega)) hk.next_le hok hext

/-- A call kept but for placement constraints (`find`) keeps `MInv`. -/
theorem MInv.keepsP (h : MInv L E u bt bf bp bc N b x M) (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N)
    (hk : KeepsP M M') (hok : MemOK M') : MInv L E u bt bf bp bc N b x M' :=
  h.of_low hlt (fun c hc => hk.old (by have := h.next; bomega)) hk.next_le hok (h.ext.of_ext hk.ext)

/-- The binding of `putchar`'s definition by a call of it keeps `MInv`. -/
theorem MInv.recordExt (h : MInv L E u bt bf bp bc N b x M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bt bf bp bc N b x (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) :=
  { h with ok := h.ok.recordExt _ _ _, ext := ExtInv.recordExt rfl hx }

/-- A store to `v` of an `int`. -/
theorem MInv.storeV (h : MInv L E u bt bf bp bc N b x M) (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N) {x' : Int}
    (hx : Fits true 4 x') : MInv L E u bt bf bp bc N b x' (storeMem M (b + 1) 4 x') := by
  have hN := h.hN
  obtain ⟨blk, hb, ha, hs⟩ := h.vblk
  obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 x'
  exact h.of_frame (fun b' hb'' => storeMem_blocks_ne (by have := hlt b' hb''; bomega))
    (storeMem_blocks_ne (by bomega)) (by rw [storeMem_next]; exact Nat.le_refl _)
    (h.ok.storeMem (fun blk₀ h₀ => by rw [hb] at h₀; cases h₀; exact hs) _ _) (h.ext.of_ext storeMem_extCalls')
    (by rw [cellVal_storeMem' (cellAt_of_cellVal h.cv), (mLV_v_int h.target).wrap hx])
    ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩

end


/-! ### The values of `table`, `end` and `table + 12` -/

section
variable {L : Linked} {a : Act} {M : Mem} {bt : BlockId} (hT : L.target = Target.x86_64_linux)
include hT

/-- The extent the decay of `table` checks: no bytes, at `int`'s
alignment. -/
theorem decayExtent_table (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "table" none)) tArr .lvalue l) = (0, 4) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .int) (q := {}) (an := none)
    (n := 12) (sz := 4) (al := 4) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **`table`**, decayed: the start of its block. -/
theorem ptrVal_tableE (hr : refBlock (mX L a) (.global "table" none) = some bt) (htb : TableBlock bt M)
    (l₁ l₂ : SrcPos) : ptrVal (mX L a) M (tableE l₁ l₂) = some (.blk bt 0 .whole) := by
  obtain ⟨blk, hb, hin, hk, hal, -⟩ := htb
  refine ptrVal_decay rfl hr hb ?_
  show DecayOK blk (decayExtent L a M _).1 (decayExtent L a M _).2
  rw [decayExtent_table hT]
  exact ⟨hin.alive, by simp [Block.isObject, hk], Nat.zero_le _, .inl (by rw [hal]; decide)⟩

/-- **`table + 12`**: 48 bytes on, one past its last element. -/
theorem ptrVal_endE (hr : refBlock (mX L a) (.global "table" none) = some bt) (htb : TableBlock bt M)
    (l : List SrcPos) : ptrVal (mX L a) M (endE l) = some (.blk bt 48 .whole) := by
  have h := htb
  obtain ⟨blk, hb, hin, hk, -, -⟩ := h
  have := ptrVal_ptrAdd (X := mX L a) (m := M) (sz := 4) (pt := tP) (cat := .rvalue) (l := l[3]!)
    (i := .mk (.intConst 12) tI .rvalue l[2]!) (k := 12) (ptrVal_tableE hT hr htb l[0]! l[1]!) rfl hb hin.alive
    (by simp [Block.isObject, hk]) (by omega) (by omega) (by rw [hin.size]; decide)
  exact this

/-- **The value of `end`**, from its cell `b`. -/
theorem ptrVal_rdEnd {b : BlockId} (ha : a.locals "end" = some b) (hd : declVol (mX L a) (.local "end") = false)
    {p : Ptr} (hc : ptrCellAt M b 0 8 = some p) (l₁ l₂ : SrcPos) : ptrVal (mX L a) M (rdP "end" l₁ l₂) = some p := by
  simp only [ptrVal, readPtr, hd]
  simp only [show refBlock (mX L a) (.local "end") = some b from ha, access_tP hT]
  simp [ptrTy, QualType.ty, QualType.quals, hc]

/-- **The arguments of `find(table, end, v)`**, in `mAt`: the start of
`table`, the pointer `end` holds, and `v`'s value. -/
theorem argVals_findArgs {u : Nat} {b c : BlockId} (hr : L.resolve u "table" = some bt) (htb : TableBlock bt M)
    {p : Ptr} (hce : ptrCellAt M b 0 8 = some p) {x : Int} (hcv : cellVal M (b + 1) 4 true 4 = some x)
    (l : List SrcPos) :
    argVals (mX L (mAt u b c)) M (findArgs l).toList = some [.ptr (.blk bt 0 .whole), .ptr p, .int x] := by
  have h₁ := ptrVal_tableE (a := mAt u b c) hT (refBlock_global hr) htb l[0]! l[1]!
  have h₂ := ptrVal_rdEnd (a := mAt u b c) hT (mAt_end u b c) (declVol_mAt (.inl rfl)) hce l[2]! l[3]!
  have h₃ := pv_rdV hT (mAt_v u b c) (declVol_mAt (.inr (.inl rfl))) hcv l[4]! l[5]!
  have n₁ : pureVal (mX L (mAt u b c)) M (tableE l[0]! l[1]!) = none := by
    simp [pureVal, intConvKind]
  have n₂ : pureVal (mX L (mAt u b c)) M (rdP "end" l[2]! l[3]!) = none := by
    simp [pureVal, readVal, intTy, QualType.ty]
  simp only [argVals, argVal, n₁, n₂, h₁, h₂, h₃, Option.map_some]
end


/-! ### `main`'s locals allocated -/

/-- The block of `main`'s local `x`, of `n` bytes, allocated in `M`. -/
abbrev lAlloc (L : Linked) (u : Nat) (x : String) (n : Nat) (M : Mem) : Mem × BlockId :=
  M.alloc n (localAlign L.target (L.comps u) (L.enums u) (mLV x)) (L.declTy u (mLV x).type)
    (.object true) .unit (regLikeIn mainBody (mLV x))

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem lAlloc_eq {x : String} {n : Nat} (hx : (x = "end" ∧ n = 8) ∨ (x = "v" ∧ n = 4) ∨ (x = "at" ∧ n = 8))
    (M : Mem) :
    lAlloc L u x n M = M.alloc n n (L.declTy u (mLV x).type) (.object true) .unit (regLikeIn mainBody (mLV x)) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [lAlloc]; rw [hT]; rfl)

omit hT in
theorem lAlloc_next (x : String) (n : Nat) (M : Mem) : (lAlloc L u x n M).2 = M.next := by simp [Mem.alloc]

omit hT in
theorem lAlloc_next' (x : String) (n : Nat) (M : Mem) : (lAlloc L u x n M).1.next = M.next + 1 := by
  simp [Mem.alloc]

omit hT in
theorem lAlloc_blocks_ne {x : String} {n : Nat} (M : Mem) {c : BlockId} (hc : c ≠ M.next) :
    (lAlloc L u x n M).1.blocks c = M.blocks c := alloc_blocks_ne hc

omit hT in
theorem lAlloc_extCalls (x : String) (n : Nat) (M : Mem) : (lAlloc L u x n M).1.extCalls = M.extCalls := rfl

theorem lAlloc_memOK {x : String} {n : Nat} (hx : (x = "end" ∧ n = 8) ∨ (x = "v" ∧ n = 4) ∨ (x = "at" ∧ n = 8))
    {M : Mem} (hok : MemOK M) : MemOK (lAlloc L u x n M).1 := by
  rw [lAlloc_eq hT hx]
  rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hok.alloc (by decide) (by decide)

theorem lAlloc_cellAt {x : String} {n : Nat} (hx : (x = "end" ∧ n = 8) ∨ (x = "v" ∧ n = 4) ∨ (x = "at" ∧ n = 8))
    (M : Mem) : CellAt (lAlloc L u x n M).1 M.next n n := by
  rw [lAlloc_eq hT hx]
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)

theorem lAlloc_blk {x : String} {n : Nat} (hx : (x = "end" ∧ n = 8) ∨ (x = "v" ∧ n = 4) ∨ (x = "at" ∧ n = 8))
    (M : Mem) : ∃ blk, (lAlloc L u x n M).1.blocks M.next = some blk ∧ blk.alive = true ∧ blk.shared = false := by
  rw [lAlloc_eq hT hx]; simp [Mem.alloc, Mem.update]
end

end TrackerTheorems.Ptrdiff
