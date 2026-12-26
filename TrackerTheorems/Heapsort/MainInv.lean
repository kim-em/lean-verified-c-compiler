/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainFacts
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Logic.Bits

/-!
# The memory of `main`'s body

`MInv` says what `main`'s body keeps of the memory once its locals are
declared and `i` set: it is sound, with no definition of `putchar`
fixed but one the calls may fix (`ExtInv`); the blocks of `print_uint`,
`putchar` (`PBlocks`) and `sift` (`SiftBlock`) live; `heap`'s block
`bh` holding the records `a` (`HeapHolds`), each key and serial an
`unsigned` (`Fits`); the globals' blocks below `b`, and `heap`'s not a
function's; the locals' blocks `b`, ..., `b + 4` private cells, `seed`,
`serials` and `sum` holding `x`, `sr` and `sm`, `i` holding `i`, and `n`
holding `v` if `n = some v` (before `n = N - 1`, `n` is only a cell).

A memory whose blocks below `b + 5` other than `heap`'s are as they were,
with the heap holding records `a'` that fit, sound, with `ExtInv` and a
`next` no lower, keeps `MInv` with `a'` (`MInv.of_low`). So do: the
comparisons a condition records (`MInv.observed`); a call that keeps the
memory but for the definition of `putchar` (`MInv.keepsE`,
`MInv.recordExt`); a call of `sift`, whose memory is kept but for placement
constraints from `heapSet M bh a'` (`MInv.sift`); the writes of a key or
a serial into the heap (`MInv.setKey`, `MInv.setSerial`); and the stores
to the locals
(`MInv.storeSeed`, `MInv.storeSerials`, `MInv.storeSum`, `MInv.storeI`,
`MInv.storeN`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s body** (module documentation). -/
structure MInv (L : Linked) (E : EnvSpec) (u bp bc bs bh : Nat) (b : BlockId) (x sr sm : Nat) (i : Int)
    (n : Option Int) (a : Arr) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PBlocks u bp bc M
  sb : SiftBlock u bs M
  hh : HeapHolds bh M a
  fits : Fits a
  lt : bp < b ∧ bc < b ∧ bs < b ∧ bh < b
  dis : bh ≠ bp ∧ bh ≠ bc ∧ bh ≠ bs
  next : b + 4 < M.next
  cx : cellVal M b 8 false 8 = some (x : Int)
  csr : cellVal M (b + 1) 8 false 8 = some (sr : Int)
  csm : cellVal M (b + 2) 8 false 8 = some (sm : Int)
  ci : cellVal M (b + 3) 4 true 4 = some i
  cn : CellAt M (b + 4) 4 4
  vn : ∀ v, n = some v → cellVal M (b + 4) 4 true 4 = some v
  priv : ∀ c, b ≤ c → c < b + 5 → ∀ blk, M.blocks c = some blk → blk.shared = false

/-- The blocks below `b + 5` of `M'` other than `heap`'s are those of `M`. -/
def Low (b : BlockId) (bh : Nat) (M M' : Mem) : Prop := ∀ c, c < b + 5 → c ≠ bh → M'.blocks c = M.blocks c

section
variable {L : Linked} {E : EnvSpec} {u bp bc bs bh : Nat} {b : BlockId} {x sr sm : Nat} {i : Int} {j : Nat}
  {n : Option Int} {a a' : Arr} {M M' : Mem}

/-- **New cells, the same functions**: a memory whose blocks below `b`
other than `heap`'s are as they were, with the facts of `MInv` for its
heap and locals, keeps `MInv`. -/
theorem MInv.of_cells (h : MInv L E u bp bc bs bh b x sr sm i n a M) {x' sr' sm' : Nat} {i' : Int} {n' : Option Int}
    (hlow : ∀ c, c < b → c ≠ bh → M'.blocks c = M.blocks c) (hh : HeapHolds bh M' a') (hf : Fits a')
    (hn : M.next ≤ M'.next) (hok : MemOK M') (hext : ExtInv L E u pcFty M')
    (hx : cellVal M' b 8 false 8 = some (x' : Int)) (hsr : cellVal M' (b + 1) 8 false 8 = some (sr' : Int))
    (hsm : cellVal M' (b + 2) 8 false 8 = some (sm' : Int)) (hi : cellVal M' (b + 3) 4 true 4 = some i')
    (hcn : CellAt M' (b + 4) 4 4) (hvn : ∀ v, n' = some v → cellVal M' (b + 4) 4 true 4 = some v)
    (hpriv : ∀ c, b ≤ c → c < b + 5 → ∀ blk, M'.blocks c = some blk → blk.shared = false) :
    MInv L E u bp bc bs bh b x' sr' sm' i' n' a' M' := by
  have hlt := h.lt
  have hd := h.dis
  obtain ⟨⟨blk, hb₁, ha, hk⟩, blk', hb₂, ha', hk'⟩ := h.pb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.sb
  exact {
    target := h.target
    ok := hok
    ext := hext
    pb := ⟨⟨blk, by rw [hlow _ hlt.1 (Ne.symm hd.1), hb₁], ha, hk⟩,
      blk', by rw [hlow _ hlt.2.1 (Ne.symm hd.2.1), hb₂], ha', hk'⟩
    sb := ⟨blk₃, by rw [hlow _ hlt.2.2.1 (Ne.symm hd.2.2), hb₃], ha₃, hk₃⟩
    hh := hh
    fits := hf
    lt := h.lt
    dis := h.dis
    next := Nat.lt_of_lt_of_le h.next hn
    cx := hx
    csr := hsr
    csm := hsm
    ci := hi
    cn := hcn
    vn := hvn
    priv := hpriv }

/-- **A memory whose blocks below `b + 5` but `heap`'s are as they
were** keeps `MInv`, with the records `a'` the heap holds. -/
theorem MInv.of_low (h : MInv L E u bp bc bs bh b x sr sm i n a M) (hlow : Low b bh M M') (hh : HeapHolds bh M' a')
    (hf : Fits a') (hn : M.next ≤ M'.next) (hok : MemOK M') (hext : ExtInv L E u pcFty M') :
    MInv L E u bp bc bs bh b x sr sm i n a' M' := by
  have hlt := h.lt.2.2.2
  refine h.of_cells (fun c hc hne => hlow c (by bomega) hne) hh hf hn hok hext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cellVal_eqB (hlow b (by bomega) (by bomega))]; exact h.cx
  · rw [cellVal_eqB (hlow (b + 1) (by bomega) (by bomega))]; exact h.csr
  · rw [cellVal_eqB (hlow (b + 2) (by bomega) (by bomega))]; exact h.csm
  · rw [cellVal_eqB (hlow (b + 3) (by bomega) (by bomega))]; exact h.ci
  · exact cellAt_eqB (hlow (b + 4) (by bomega) (by bomega)) h.cn
  · intro v hv; rw [cellVal_eqB (hlow (b + 4) (by bomega) (by bomega))]; exact h.vn v hv
  · intro c h1 h2 blk hb'
    exact h.priv c h1 h2 blk (by rw [← hlow c h2 (by bomega)]; exact hb')

/-- **The comparisons a condition records** keep `MInv`. -/
theorem MInv.observed (h : MInv L E u bp bc bs bh b x sr sm i n a M) (ho : Observed M M') :
    MInv L E u bp bc bs bh b x sr sm i n a M' := by
  have hok := h.ok.observed ho
  have hhh := h.hh.of_blocks (by rw [ho.blocks])
  obtain ⟨cs, rfl, -⟩ := ho
  exact h.of_low (fun _ _ _ => rfl) hhh h.fits (Nat.le_refl _) hok (h.ext.of_ext rfl)

/-- **A call that keeps the memory but for the definition of `putchar`**
(`KeepsE`), with `ExtInv` after it, keeps `MInv`. -/
theorem MInv.keepsE (h : MInv L E u bp bc bs bh b x sr sm i n a M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u bp bc bs bh b x sr sm i n a M' := by
  have hnx := h.next
  have hlt := h.lt.2.2.2
  exact h.of_low (fun c hc _ => hk.old c (by bomega)) (h.hh.of_blocks (hk.old bh (by bomega))) h.fits hk.next_le hok
    hext

/-- The binding of `putchar`'s definition by a call of it keeps `MInv`. -/
theorem MInv.recordExt (h : MInv L E u bp bc bs bh b x sr sm i n a M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bp bc bs bh b x sr sm i n a (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) :=
  { h with ok := h.ok.recordExt _ _ _, ext := ExtInv.recordExt rfl hx }

/-- **A write over the heap's block alone** keeps `MInv`, with the
records it leaves. -/
theorem MInv.setHeap (h : MInv L E u bp bc bs bh b x sr sm i n a M) {off : Nat} {bs' : List AByte}
    (hh : HeapHolds bh (setMem M bh off bs') a') (hf : Fits a') (hbs : AmbJoin M (BytesAmb bs') := by amb_none) :
    MInv L E u bp bc bs bh b x sr sm i n a' (setMem M bh off bs') := by
  obtain ⟨blk, hb, hok, -⟩ := h.hh
  exact h.of_low (fun c _ hne => setMem_blocks_ne hne) hh hf (by rw [setMem_next]; exact Nat.le_refl _)
    (h.ok.setMem (fun blk' hb' => by rw [hb] at hb'; cases hb'; exact hok.shared) _ _ hbs) (h.ext.of_ext setMem_extCalls)

/-- **A store into the key of record `c`** (`heap[c].key = v`). -/
theorem MInv.setKey (h : MInv L E u bp bc bs bh b x sr sm i n a M) {c : Nat} (hc : c < 5000) {v : Nat}
    (hv : v < 2 ^ 32) :
    MInv L E u bp bc bs bh b x sr sm i n (updA a c (v, (a c).2))
      (setMem M bh (8 * c) ((bytesOfInt 4 (v : Int)).map VerifiedCC.C.AByte.int)) :=
  h.setHeap (h.hh.setKey hc v) fun j hj => by
    unfold updA; split
    · subst_vars; exact ⟨hv, (h.fits _ hj).2⟩
    · exact h.fits j hj

/-- **A store into the serial of record `c`** (`heap[c].serial = v`). -/
theorem MInv.setSerial (h : MInv L E u bp bc bs bh b x sr sm i n a M) {c : Nat} (hc : c < 5000) {v : Nat}
    (hv : v < 2 ^ 32) :
    MInv L E u bp bc bs bh b x sr sm i n (updA a c ((a c).1, v))
      (setMem M bh (8 * c + 4) ((bytesOfInt 4 (v : Int)).map VerifiedCC.C.AByte.int)) :=
  h.setHeap (h.hh.setSerial hc v) fun j hj => by
    unfold updA; split
    · subst_vars; exact ⟨(h.fits _ hj).1, hv⟩
    · exact h.fits j hj

/-- **A call of `sift`**, which leaves a memory kept but for placement
constraints from `heapSet M bh a'`, keeps `MInv` with `a'`. -/
theorem MInv.sift (h : MInv L E u bp bc bs bh b x sr sm i n a M) (hk : KeepsP (heapSet M bh a') M') (hok : MemOK M')
    (hf : Fits a') : MInv L E u bp bc bs bh b x sr sm i n a' M' := by
  have hnx := h.next
  have hlt := h.lt.2.2.2
  obtain ⟨blk, hb, hokb, -⟩ := h.hh
  have hs : (heapSet M bh a').next = M.next := by rw [heapSet, setMem_next]
  have hh : HeapHolds bh M' a' := HeapHolds.of_keepsP hb hokb (by bomega) hk
  exact h.of_low (fun c hc hne => by rw [hk.old (by rw [hs]; bomega), heapSet, setMem_blocks_ne hne]) hh hf
    (by have := hk.next_le; rw [hs] at this; exact this) hok
    (h.ext.of_ext (by rw [hk.ext, heapSet, setMem_extCalls]))

/-! ### Stores to the locals -/

/-- **A store keeps the locals' blocks private**: a store changes no
block's `shared` flag (`storeMem_flags`). -/
theorem priv_storeMem {b : BlockId} {M : Mem}
    (hp : ∀ c', b ≤ c' → c' < b + 5 → ∀ blk, M.blocks c' = some blk → blk.shared = false) (c : BlockId) (nb : Nat)
    (v : Int) : ∀ c', b ≤ c' → c' < b + 5 → ∀ blk, (storeMem M c nb v).blocks c' = some blk → blk.shared = false := by
  intro c' h1' h2' blk hb'
  by_cases e : c' = c
  · subst e
    cases hb₀ : M.blocks c' with
    | none => simp [storeMem, hb₀] at hb'
    | some blk₀ =>
      obtain ⟨blk'', hb'', -, hs⟩ := storeMem_flags hb₀ nb v
      rw [hb'] at hb''; cases hb''; rw [hs]; exact hp _ h1' h2' blk₀ hb₀
  · exact hp c' h1' h2' blk (by rw [← storeMem_blocks_ne e]; exact hb')

/-- A store to a local's block `c`, `b ≤ c < b + 5`: the blocks other
than `c` are kept, and the soundness and `ExtInv`. -/
theorem MInv.store_facts (h : MInv L E u bp bc bs bh b x sr sm i n a M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 5)
    (nb : Nat) (v : Int) :
    (∀ c', c' ≠ c → (storeMem M c nb v).blocks c' = M.blocks c') ∧ MemOK (storeMem M c nb v) ∧
      ExtInv L E u pcFty (storeMem M c nb v) ∧
      (∀ c', b ≤ c' → c' < b + 5 → ∀ blk, (storeMem M c nb v).blocks c' = some blk → blk.shared = false) :=
  ⟨fun _ e => storeMem_blocks_ne e, h.ok.storeMem (h.priv c h1 h2) _ _, h.ext.of_ext storeMem_extCalls',
    priv_storeMem h.priv c nb v⟩

theorem MInv.store_low (_h : MInv L E u bp bc bs bh b x sr sm i n a M) {c : BlockId} (h1 : b ≤ c) (nb : Nat) (v : Int)
    {c' : BlockId} (hc' : c' < b) : (storeMem M c nb v).blocks c' = M.blocks c' := storeMem_blocks_ne (by bomega)

/-- A store to `seed`. -/
theorem MInv.storeSeed (h : MInv L E u bp bc bs bh b x sr sm i n a M) {x' : Nat} (hx : x' < 2 ^ 64) :
    MInv L E u bp bc bs bh b x' sr sm i n a (storeMem M b 8 x') := by
  obtain ⟨hne, hok, hext, hpriv⟩ := h.store_facts (Nat.le_refl _) (by bomega) 8 x'
  have hlt := h.lt.2.2.2
  refine h.of_cells (fun c hc _ => h.store_low (c := b) (Nat.le_refl _) 8 x' hc)
    (h.hh.of_blocks (hne _ (by bomega))) h.fits (by rw [storeMem_next]; exact Nat.le_refl _) hok hext ?_ ?_ ?_ ?_ ?_ ?_ hpriv
  · rw [cellVal_storeMem' (cellAt_of_cellVal h.cx)]; simp [wrapInt]; omega
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csr
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csm
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.ci
  · exact cellAt_storeMem_ne (by bomega) h.cn
  · intro v hv; rw [cellVal_storeMem_ne (by bomega)]; exact h.vn v hv

/-- A store to `serials`. -/
theorem MInv.storeSerials (h : MInv L E u bp bc bs bh b x sr sm i n a M) {sr' : Nat} (hs : sr' < 2 ^ 64) :
    MInv L E u bp bc bs bh b x sr' sm i n a (storeMem M (b + 1) 8 sr') := by
  obtain ⟨hne, hok, hext, hpriv⟩ := h.store_facts (c := b + 1) (by bomega) (by bomega) 8 sr'
  have hlt := h.lt.2.2.2
  refine h.of_cells (fun c hc _ => h.store_low (c := b + 1) (by bomega) 8 sr' hc)
    (h.hh.of_blocks (hne _ (by bomega))) h.fits (by rw [storeMem_next]; exact Nat.le_refl _) hok hext ?_ ?_ ?_ ?_ ?_ ?_ hpriv
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.cx
  · rw [cellVal_storeMem' (cellAt_of_cellVal h.csr)]; simp [wrapInt]; omega
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csm
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.ci
  · exact cellAt_storeMem_ne (by bomega) h.cn
  · intro v hv; rw [cellVal_storeMem_ne (by bomega)]; exact h.vn v hv

/-- A store to `sum`. -/
theorem MInv.storeSum (h : MInv L E u bp bc bs bh b x sr sm i n a M) {sm' : Nat} (hs : sm' < 2 ^ 64) :
    MInv L E u bp bc bs bh b x sr sm' i n a (storeMem M (b + 2) 8 sm') := by
  obtain ⟨hne, hok, hext, hpriv⟩ := h.store_facts (c := b + 2) (by bomega) (by bomega) 8 sm'
  have hlt := h.lt.2.2.2
  refine h.of_cells (fun c hc _ => h.store_low (c := b + 2) (by bomega) 8 sm' hc)
    (h.hh.of_blocks (hne _ (by bomega))) h.fits (by rw [storeMem_next]; exact Nat.le_refl _) hok hext ?_ ?_ ?_ ?_ ?_ ?_ hpriv
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.cx
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csr
  · rw [cellVal_storeMem' (cellAt_of_cellVal h.csm)]; simp [wrapInt]; omega
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.ci
  · exact cellAt_storeMem_ne (by bomega) h.cn
  · intro v hv; rw [cellVal_storeMem_ne (by bomega)]; exact h.vn v hv

/-- A store to `i`, of an `int`. -/
theorem MInv.storeI (h : MInv L E u bp bc bs bh b x sr sm i n a M) {i' : Int} (h0 : -2 ^ 31 ≤ i') (h1 : i' < 2 ^ 31) :
    MInv L E u bp bc bs bh b x sr sm i' n a (storeMem M (b + 3) 4 i') := by
  obtain ⟨hne, hok, hext, hpriv⟩ := h.store_facts (c := b + 3) (by bomega) (by bomega) 4 i'
  have hlt := h.lt.2.2.2
  refine h.of_cells (fun c hc _ => h.store_low (c := b + 3) (by bomega) 4 i' hc)
    (h.hh.of_blocks (hne _ (by bomega))) h.fits (by rw [storeMem_next]; exact Nat.le_refl _) hok hext ?_ ?_ ?_ ?_ ?_ ?_ hpriv
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.cx
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csr
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csm
  · rw [cellVal_storeMem' (cellAt_of_cellVal h.ci), (mLV_i_int (x := "i") h.target (.inl rfl)).wrap]
    simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega
  · exact cellAt_storeMem_ne (by bomega) h.cn
  · intro v hv; rw [cellVal_storeMem_ne (by bomega)]; exact h.vn v hv

/-- A store to `n`, of an `int`. -/
theorem MInv.storeN (h : MInv L E u bp bc bs bh b x sr sm i n a M) {n' : Int} (h0 : -2 ^ 31 ≤ n') (h1 : n' < 2 ^ 31) :
    MInv L E u bp bc bs bh b x sr sm i (some n') a (storeMem M (b + 4) 4 n') := by
  obtain ⟨hne, hok, hext, hpriv⟩ := h.store_facts (c := b + 4) (by bomega) (by bomega) 4 n'
  have hlt := h.lt.2.2.2
  refine h.of_cells (fun c hc _ => h.store_low (c := b + 4) (by bomega) 4 n' hc)
    (h.hh.of_blocks (hne _ (by bomega))) h.fits (by rw [storeMem_next]; exact Nat.le_refl _) hok hext ?_ ?_ ?_ ?_ ?_ ?_ hpriv
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.cx
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csr
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.csm
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.ci
  · exact cellAt_storeMem h.cn
  · rintro v ⟨⟩
    rw [cellVal_storeMem' h.cn, (mLV_i_int (x := "n") h.target (.inr rfl)).wrap]
    simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega

/-- `n`'s value, when it has one. -/
theorem MInv.cnv {v : Int} (h : MInv L E u bp bc bs bh b x sr sm i (some v) a M) : cellVal M (b + 4) 4 true 4 = some v :=
  h.vn v rfl

/-- The locals' blocks are live. -/
theorem MInv.alive (h : MInv L E u bp bc bs bh b x sr sm i n a M) {k : Nat} (hk : k < 5) :
    ∃ blk, M.blocks (b + k) = some blk ∧ blk.alive = true := by
  have hc : ∃ nb al, CellAt M (b + k) nb al := by
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · exact ⟨_, _, cellAt_of_cellVal h.cx⟩
    · exact ⟨_, _, cellAt_of_cellVal h.csr⟩
    · exact ⟨_, _, cellAt_of_cellVal h.csm⟩
    · exact ⟨_, _, cellAt_of_cellVal h.ci⟩
    · exact ⟨_, _, h.cn⟩
  obtain ⟨_, _, blk, hb, hok⟩ := hc
  exact ⟨blk, hb, hok.2.1⟩

/-- **`i++` in `main`'s loops**, `i` holding `j < 5000`: the increment of
the `int` in `i`'s cell (C17 6.5.2.4p2, no overflow), and its value
converted back to `int` is `j + 1`. -/
theorem MInv.incI (h : MInv L E u bp bc bs bh b x sr sm (j : Int) n a M) (hT : L.target = Target.x86_64_linux)
    {A : Act} (hA : MA u b A) (hj : j < 5000) (l₁ : SrcPos) :
    Inc ⟨L, A⟩ M (.mk (.var (.local "i")) tInt .lvalue l₁) true (.signed 32) tInt (b + 3) 4 true 4
      (j : Int) ((j : Int) + 1) .int ∧
    convInt L.target .int ((j : Int) + 1) = ((j + 1 : Nat) : Int) :=
  ⟨⟨⟨.local "i", tInt, l₁, rfl, hA.i, rfl, hA.declVol (by simp), access_int hT, rfl⟩, h.ci,
      ⟨.int, true, 32, rfl, rfl, by
        rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩,
    by rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl⟩
end

end TrackerTheorems.Heapsort
