/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.HeapRead
import TrackerTheorems.Logic.MemOK
import VerifiedCCLogic.InitAgg

/-!
# The exchange of two records of `heap` through `t`

Both `sift` and `main` exchange two records of the heap with the three
structure assignments

    t = heap[i]; heap[i] = heap[c]; heap[c] = t;

(`struct rec t` a local; C17 6.5.16.1p2: each copies the right operand's
8 bytes, `struct rec` having no padding). From a memory whose heap holds
`a`, with `i ≠ c` below 5000 and `t`'s block `bt` a writable 8-byte slot
aligned to 4, other than the heap's, the three statements leave the
heap holding `swapA a i c` and `t` the bytes of the record `a i`
(`exec_swapRecs`, by `exec_assignAggStmt` three times): the memory
`swapMem M bt bh a i c`. The index expressions are pure and keep their
values while only `bt` and `bh` change (`SameBut`; for an `int` local
read, `pureVal_rdLocal_sameBut`).

* `HeapHolds.readAt`, `HeapHolds.slotAt`, `HeapHolds.bytesAt`: a record
  of the heap as the structure assignment reads and writes it.
* `asgAgg_tHeap`, `asgAgg_heapHeap`, `asgAgg_heapT`: the premises of
  the three assignments.
* `swapMem_heapHolds`, `swapMem_sameBut`, `swapMem_next`,
  `swapMem_bytesAt_t`, `swapMem_slotAt_t`, `MemOK.swapMem`: what the
  exchange leaves.
* `exec_initT`: the declaration `struct rec t = { 0, 0 };` before the
  exchange (both functions declare `t` so), leaving `t`'s bytes zero.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Memories that differ only in two blocks -/

/-- **`M'` has `M`'s blocks but for `bt` and `bh`.** -/
def SameBut (bt bh : BlockId) (M M' : Mem) : Prop := ∀ b, b ≠ bt → b ≠ bh → M'.blocks b = M.blocks b

theorem SameBut.refl (bt bh : BlockId) (M : Mem) : SameBut bt bh M M := fun _ _ _ => rfl

theorem SameBut.trans {bt bh : BlockId} {M₁ M₂ M₃ : Mem} (h₁ : SameBut bt bh M₁ M₂) (h₂ : SameBut bt bh M₂ M₃) :
    SameBut bt bh M₁ M₃ := fun b h h' => (h₂ b h h').trans (h₁ b h h')

theorem SameBut.setMem {bt bh : BlockId} {M M' : Mem} (h : SameBut bt bh M M') {b : BlockId} (hb : b = bt ∨ b = bh)
    (off : Nat) (bs : List AByte) : SameBut bt bh M (VerifiedCC.Logic.setMem M' b off bs) := by
  intro b' h₁ h₂
  rw [setMem_blocks_ne (by rcases hb with rfl | rfl <;> assumption)]
  exact h b' h₁ h₂

/-- **The value of an `int` local, read**, is the same in a memory with
the same blocks but for two others than the local's. -/
theorem pureVal_rdLocal_sameBut {X : Ctx} {bt bh : BlockId} {M M' : Mem} (h : SameBut bt bh M M') {x : String}
    {bx : BlockId} (hb : X.act.locals x = some bx) (h₁ : bx ≠ bt) (h₂ : bx ≠ bh) (t : QualType) (l₁ : SrcPos)
    (cv : Bool) (fe : Bool) (rp : List ConvKind) (ty : QualType) (cat : ValueCat) (l₂ : SrcPos) :
    pureVal X M' (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) cv fe rp) ty cat l₂) =
      pureVal X M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) cv fe rp) ty cat l₂) := by
  have hcv : ∀ n s al, cellVal M' bx n s al = cellVal M bx n s al := fun n s al => by
    simp only [cellVal, h bx h₁ h₂]
  simp only [pureVal, readVal, refBlock, hb]
  split
  · split
    · rename_i heq _
      cases heq; exact hcv _ _ _
    · rfl
  · rfl

/-! ### A record of the heap -/

section
variable {bh : BlockId} {M : Mem} {a : Arr} {j : Nat}

theorem HeapHolds.readAt (h : HeapHolds bh M a) (hj : j < 5000) : ReadAt M bh (8 * j) 8 4 := by
  obtain ⟨blk, hb, hok, -⟩ := h
  exact ⟨blk, hb, by decide, hok.alive, hok.isObject, by rw [hok.size]; omega, .inl (by rw [hok.align]; decide),
    ⟨2 * j, by omega⟩, by decide, hok.vol⟩

theorem HeapHolds.slotAt (h : HeapHolds bh M a) (hj : j < 5000) : SlotAt M bh (8 * j) 8 4 := by
  obtain ⟨blk, hb, hok⟩ := h.readAt hj
  obtain ⟨blk', hb', hok', -⟩ := h
  rw [hb] at hb'; cases hb'
  exact ⟨blk, hb, hok, writableBytes_of_blockConstFree (by simp [Block.isWritable, hok'.kind]) hok'.constFree _ _⟩

theorem HeapHolds.bytesAt (h : HeapHolds bh M a) (hj : j < 5000) : bytesAt M bh (8 * j) 8 = some (recBytes (a j)) := by
  obtain ⟨blk, hb, -, hg⟩ := h.recAt hj
  simp [VerifiedCC.Logic.bytesAt, hb, hg]

/-- **Two writes of the heap's records** are one. -/
theorem HeapHolds.heapSet_heapSet (h : HeapHolds bh M a) (x y : Arr) :
    heapSet (heapSet M bh x) bh y = heapSet M bh y := by
  obtain ⟨blk, hb, -, -⟩ := h
  have hl : (heapBytes x).length ≤ (heapBytes y).length := by simp [heapBytes_length]
  have h1 : (heapSet M bh x).blocks bh = some (Mem.setBytes blk 0 (heapBytes x)) := by
    simp [heapSet, VerifiedCC.Logic.setMem, hb, Mem.update]
  simp only [heapSet, VerifiedCC.Logic.setMem] at h1 ⊢
  rw [h1, hb]
  simp only [Mem.update, setBytes_setBytes_same blk 0 hl]
  congr 1
  funext b'
  by_cases e : b' = bh <;> simp [e]
end

/-! ### The three assignments -/

section
variable {L : Linked} {A : Act} {bh bt : BlockId} {M : Mem} {a : Arr}

/-- No element of `heap` is `volatile`, whatever the index expression. -/
theorem volFree_heapE (hX : HeapCtx ⟨L, A⟩ bh) (k : Ast.Expr) (l : List SrcPos) :
    volFree ⟨L, A⟩ (heapE k l) = true := by
  have hu := hX.unit
  have hc := hX.comps
  simp only [volFree, namedObj, ptrObj, pendAcc, hu]
  cases constOff L.target false k <;>
    simp (config := { decide := true }) [natIdx, subscriptObj, Option.map, program, QualType.quals] <;> rfl

theorem volFree_lvT (htv : declVol ⟨L, A⟩ (.local "t") = false) (l : SrcPos) : volFree ⟨L, A⟩ (lvT l) = true := by
  simp only [declVol] at htv
  cases h : A.localVar "t" <;> simp_all [volFree, namedObj]

theorem arrNoVol_heapE (hX : HeapCtx ⟨L, A⟩ bh) (k : Ast.Expr) (l : List SrcPos) :
    arrNoVol ⟨L, A⟩ (heapE k l) = true := by
  have hu := hX.unit
  have hc := hX.comps
  simp only [arrNoVol, namedObj, ptrObj, pendAcc, hu]
  cases constOff L.target false k <;>
    simp (config := { decide := true }) [natIdx, subscriptObj, Option.map, program, QualType.quals, arrayQuals] <;> rfl

theorem noVolIn_rec (hX : HeapCtx ⟨L, A⟩ bh) : ¬ VolIn (L.comps A.unit) tRec := by
  rw [show L.comps A.unit = program.composites from hX.comps]
  exact noVolIn_ints (c := 10) rfl (by decide) rfl rfl

theorem objSize_rec (hX : HeapCtx ⟨L, A⟩ bh) : objSize L.target (L.comps A.unit) (L.enums A.unit) tRec.ty = some 8 := by
  rw [show L.comps A.unit = program.composites from hX.comps, show L.target = _ from hX.target]; rfl

theorem objAlign_rec (hX : HeapCtx ⟨L, A⟩ bh) : objAlign L.target (L.comps A.unit) (L.enums A.unit) tRec.ty = some 4 := by
  rw [show L.comps A.unit = program.composites from hX.comps, show L.target = _ from hX.target]; rfl

theorem laidOut_rec (hX : HeapCtx ⟨L, A⟩ bh) : LaidOut L.target (L.comps A.unit) (L.enums A.unit) tRec.ty := by
  rw [show L.comps A.unit = program.composites from hX.comps]
  exact laidOut_ints (c := 10) rfl (by decide)

theorem noPad_rec (hX : HeapCtx ⟨L, A⟩ bh) (o : Nat) : ¬ PadAt L.target (L.comps A.unit) (L.enums A.unit) tRec.ty o := by
  rw [show L.comps A.unit = program.composites from hX.comps, show L.enums A.unit = program.enums from hX.enums, show L.target = _ from hX.target]
  exact noPad_ints (c := 10) rfl (by decide) o

variable (hX : HeapCtx ⟨L, A⟩ bh) (hH : HeapHolds bh M a)
include hX hH

/-- **`t = heap[k]`**, for `k`'s value `i < 5000`. -/
theorem asgAgg_tHeap (htb : A.locals "t" = some bt) (htv : declVol ⟨L, A⟩ (.local "t") = false)
    (hta : ∀ l, arrNoVol ⟨L, A⟩ (lvT l) = true) (hbt : bt ≠ bh)
    (hts : SlotAt M bt 0 8 4) {k : Ast.Expr} {i : Nat} (hk : pureVal ⟨L, A⟩ M k = some (i : Int)) (hi : i < 5000)
    (l₀ : SrcPos) (l : List SrcPos) :
    AsgAgg ⟨L, A⟩ M (lvT l₀) (heapE k l) bt 0 bh (8 * i) 8 4 (recBytes (a i)) where
  loc := locVal_var (by simp [refBlock, htb])
  srcLoc := locVal_heapE hX hH hk (by omega) l
  vol := volFree_lvT htv l₀
  srcVol := volFree_heapE hX k l
  arrVol := hta l₀
  srcArrVol := arrNoVol_heapE hX k l
  nonvol := rfl
  srcNonvol := rfl
  sameTy := rfl
  comp := ⟨10, rfl⟩
  noVolIn := noVolIn_rec hX
  size := objSize_rec hX
  align := objAlign_rec hX
  laid := laidOut_rec hX
  noPad := fun o _ => noPad_rec hX o
  read := hH.readAt hi
  bytes := hH.bytesAt hi
  slot := hts
  overlap := .inr (.inl hbt)

/-- **`heap[k₁] = heap[k₂]`**, for the values `i` and `c` below 5000
(the objects are the same or disjoint, C17 6.5.16.1p3). -/
theorem asgAgg_heapHeap {k₁ k₂ : Ast.Expr} {i c : Nat} (hk₁ : pureVal ⟨L, A⟩ M k₁ = some (i : Int))
    (hk₂ : pureVal ⟨L, A⟩ M k₂ = some (c : Int)) (hi : i < 5000) (hc : c < 5000)
    (l₁ l₂ : List SrcPos) :
    AsgAgg ⟨L, A⟩ M (heapE k₁ l₁) (heapE k₂ l₂) bh (8 * i) bh (8 * c) 8 4 (recBytes (a c)) where
  loc := locVal_heapE hX hH hk₁ (by omega) l₁
  srcLoc := locVal_heapE hX hH hk₂ (by omega) l₂
  vol := volFree_heapE hX k₁ l₁
  srcVol := volFree_heapE hX k₂ l₂
  arrVol := arrNoVol_heapE hX k₁ l₁
  srcArrVol := arrNoVol_heapE hX k₂ l₂
  nonvol := rfl
  srcNonvol := rfl
  sameTy := rfl
  comp := ⟨10, rfl⟩
  noVolIn := noVolIn_rec hX
  size := objSize_rec hX
  align := objAlign_rec hX
  laid := laidOut_rec hX
  noPad := fun o _ => noPad_rec hX o
  read := hH.readAt hc
  bytes := hH.bytesAt hc
  slot := hH.slotAt hi
  overlap := by omega

/-- **`heap[k] = t`**, for `k`'s value `c < 5000`, `t` holding the
record `r`'s bytes. -/
theorem asgAgg_heapT (htb : A.locals "t" = some bt) (htv : declVol ⟨L, A⟩ (.local "t") = false)
    (hta : ∀ l, arrNoVol ⟨L, A⟩ (lvT l) = true) (hbt : bt ≠ bh)
    (hts : SlotAt M bt 0 8 4) {r : Rec} (htr : bytesAt M bt 0 8 = some (recBytes r)) {k : Ast.Expr} {c : Nat}
    (hk : pureVal ⟨L, A⟩ M k = some (c : Int)) (hc : c < 5000) (l : List SrcPos) (l₀ : SrcPos) :
    AsgAgg ⟨L, A⟩ M (heapE k l) (lvT l₀) bh (8 * c) bt 0 8 4 (recBytes r) where
  loc := locVal_heapE hX hH hk (by omega) l
  srcLoc := locVal_var (by simp [refBlock, htb])
  vol := volFree_heapE hX k l
  srcVol := volFree_lvT htv l₀
  arrVol := arrNoVol_heapE hX k l
  srcArrVol := hta l₀
  nonvol := rfl
  srcNonvol := rfl
  sameTy := rfl
  comp := ⟨10, rfl⟩
  noVolIn := noVolIn_rec hX
  size := objSize_rec hX
  align := objAlign_rec hX
  laid := laidOut_rec hX
  noPad := fun o _ => noPad_rec hX o
  read := hts.readAt
  bytes := htr
  slot := hH.slotAt hc
  overlap := .inr (.inl (Ne.symm hbt))
end

/-! ### The exchange -/

/-- **The memory the exchange leaves**: `t`'s block holding the record
`a i`, the heap `swapA a i c`. -/
abbrev swapMem (M : Mem) (bt bh : BlockId) (a : Arr) (i c : Nat) : Mem :=
  heapSet (VerifiedCC.Logic.setMem M bt 0 (recBytes (a i))) bh (swapA a i c)

section
variable {M : Mem} {bt bh : BlockId} {a : Arr} {i c : Nat}

theorem swapMem_heapHolds (hH : HeapHolds bh M a) (hbt : bt ≠ bh) : HeapHolds bh (swapMem M bt bh a i c) (swapA a i c) := by
  obtain ⟨blk, hb, hok, -⟩ := hH
  exact heapHolds_heapSet (by rw [setMem_blocks_ne (Ne.symm hbt)]; exact hb) hok

theorem swapMem_next : (swapMem M bt bh a i c).next = M.next := by simp [heapSet]

theorem swapMem_sameBut : SameBut bt bh M (swapMem M bt bh a i c) :=
  ((SameBut.refl bt bh M).setMem (.inl rfl) _ _).setMem (.inr rfl) _ _

/-- `t`'s block after the exchange: its bytes those of the record `a i`. -/
theorem swapMem_bytesAt_t (hbt : bt ≠ bh) (hts : (M.blocks bt).isSome) :
    bytesAt (swapMem M bt bh a i c) bt 0 8 = some (recBytes (a i)) := by
  have := bytesAt_setMem_self (bs := recBytes (a i)) (off := 0) hts
  rw [recBytes_length] at this
  show bytesAt (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M bt 0 _) bh 0 _) bt 0 8 = _
  rw [bytesAt_setMem_ne hbt, this]

theorem swapMem_slotAt_t (hts : SlotAt M bt 0 8 4) : SlotAt (swapMem M bt bh a i c) bt 0 8 4 :=
  slotAt_setMem (slotAt_setMem hts)

theorem MemOK.swapMem (hok : MemOK M) (hst : ∀ blk, M.blocks bt = some blk → blk.shared = false)
    (hsh : ∀ blk, M.blocks bh = some blk → blk.shared = false) (hbt : bt ≠ bh) :
    MemOK (swapMem M bt bh a i c) :=
  (hok.setMem hst _ _ (AmbJoin.noFrag recBytes_noFrag)).setMem
    (fun blk hb => hsh blk (by rwa [setMem_blocks_ne (Ne.symm hbt)] at hb)) _ _ (AmbJoin.noFrag heapBytes_noFrag)
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {A : Act} {bh bt : BlockId} {M : Mem}
  {a : Arr}

/-- **`t = heap[k₁]; heap[k₁'] = heap[k₂]; heap[k₂'] = t;`** (module
documentation): the index expressions `k₁`, `k₁'` of the value `i` and
`k₂`, `k₂'` of the value `c`, `i ≠ c` below 5000, in every memory with
`M`'s blocks but for `bt` and `bh`: every execution goes on to the rest
of the block in `swapMem M bt bh a i c`. -/
theorem exec_swapRecs (hX : HeapCtx ⟨L, A⟩ bh) (hH : HeapHolds bh M a) (htb : A.locals "t" = some bt)
    (htv : declVol ⟨L, A⟩ (.local "t") = false)
    (hta : ∀ l, arrNoVol ⟨L, A⟩ (lvT l) = true) (hbt : bt ≠ bh) (hts : SlotAt M bt 0 8 4) {i c : Nat}
    (hi : i < 5000) (hc : c < 5000) (hic : i ≠ c) {k₁ k₁' k₂ k₂' : Ast.Expr}
    (hk₁ : ∀ M', SameBut bt bh M M' → pureVal ⟨L, A⟩ M' k₁ = some (i : Int))
    (hk₁' : ∀ M', SameBut bt bh M M' → pureVal ⟨L, A⟩ M' k₁' = some (i : Int))
    (hk₂ : ∀ M', SameBut bt bh M M' → pureVal ⟨L, A⟩ M' k₂ = some (c : Int))
    (hk₂' : ∀ M', SameBut bt bh M M' → pureVal ⟨L, A⟩ M' k₂' = some (c : Int))
    {l₀ l₀' : SrcPos} {lh₁ lh₂ lh₃ lh₄ : List SrcPos} {cst₁ fe₁ cst₂ fe₂ cst₃ fe₃ : Bool} {rp₁ rp₂ rp₃ : List ConvKind}
    {ty₁ ty₂ ty₃ ty₁' ty₂' ty₃' : QualType} {rc₁ rc₂ rc₃ cat₁ cat₂ cat₃ : ValueCat} {rl₁ rl₂ rl₃ lc₁ lc₂ lc₃ : SrcPos}
    {ss : List Stmt} {K : Cont} {stk : List Frame}
    (hk : Exec L E log Q (.stmt .null (.seq ss K) A stk (swapMem M bt bh a i c))) :
    Exec L E log Q
      (.stmt (.expr (.mk (.assign (lvT l₀) (.mk (.conv .lvalue (heapE k₁ lh₁) cst₁ fe₁ rp₁) ty₁ rc₁ rl₁)) ty₁' cat₁ lc₁))
        (.seq (.expr (.mk (.assign (heapE k₁' lh₂) (.mk (.conv .lvalue (heapE k₂ lh₃) cst₂ fe₂ rp₂) ty₂ rc₂ rl₂)) ty₂' cat₂
            lc₂) ::
          .expr (.mk (.assign (heapE k₂' lh₄) (.mk (.conv .lvalue (lvT l₀') cst₃ fe₃ rp₃) ty₃ rc₃ rl₃)) ty₃' cat₃ lc₃) :: ss)
          K) A stk M) := by
  -- `t = heap[k₁]`
  refine exec_assignAggStmt (asgAgg_tHeap hX hH htb htv hta hbt hts (hk₁ M (.refl _ _ _)) hi l₀ lh₁) ?_
  refine exec_nullSeq ?_
  have hS₁ : SameBut bt bh M (VerifiedCC.Logic.setMem M bt 0 (recBytes (a i))) := (SameBut.refl _ _ _).setMem (.inl rfl) _ _
  have hH₁ : HeapHolds bh (VerifiedCC.Logic.setMem M bt 0 (recBytes (a i))) a :=
    hH.of_blocks (setMem_blocks_ne (Ne.symm hbt))
  -- `heap[k₁'] = heap[k₂]`
  refine exec_assignAggStmt (asgAgg_heapHeap hX hH₁ (hk₁' _ hS₁) (hk₂ _ hS₁) hi hc lh₂ lh₃) ?_
  refine exec_nullSeq ?_
  have hS₂ := hS₁.setMem (b := bh) (.inr rfl) (8 * i) (recBytes (a c))
  have hH₂ := hH₁.setMem hi (a c)
  have hts₂ : SlotAt (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M bt 0 (recBytes (a i))) bh (8 * i)
      (recBytes (a c))) bt 0 8 4 := slotAt_setMem (slotAt_setMem hts)
  have htr : bytesAt (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M bt 0 (recBytes (a i))) bh (8 * i)
      (recBytes (a c))) bt 0 8 = some (recBytes (a i)) := by
    obtain ⟨blk, hb, -⟩ := hts
    have := bytesAt_setMem_self (bs := recBytes (a i)) (off := 0) (show (M.blocks bt).isSome by simp [hb])
    rw [recBytes_length] at this
    rw [bytesAt_setMem_ne hbt, this]
  -- `heap[k₂'] = t`
  refine exec_assignAggStmt (asgAgg_heapT hX hH₂ htb htv hta hbt hts₂ htr (hk₂' _ hS₂) hc lh₄ l₀') ?_
  have he : VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem M bt 0 (recBytes (a i))) bh
      (8 * i) (recBytes (a c))) bh (8 * c) (recBytes (a i)) = swapMem M bt bh a i c := by
    rw [heapSet_setMem hH₂ hc, heapSet_setMem hH₁ hi, hH₁.heapSet_heapSet, ← swapA_eq_updA a hic]
  rw [he]
  exact hk
end

/-! ### `struct rec t = { 0, 0 };` -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {A : Act} {bh bt : BlockId} {M : Mem}

/-- **The declaration `struct rec t = { 0, 0 };`**, `t` a local of type
`struct rec` in a cell `bt` of 8 bytes aligned to 4: every execution
leaves `t`'s 8 bytes zero (`exec_initZeros`; C17 6.7.9p21 makes them so
even before the explicit zeros). -/
theorem exec_initT (hX : HeapCtx ⟨L, A⟩ bh) (htb : A.locals "t" = some bt) {lv : LocalVar}
    (hlv : A.localVar "t" = some lv) (hty : lv.type = tRec) (hc : CellAt M bt 8 4) {k : Cont} {stk : List Frame}
    (l : List SrcPos) (h : Exec L E log Q (.stmt .null k A stk (zeroMem M bt 8))) :
    Exec L E log Q (.stmt (initT l) k A stk M) := by
  have hT : L.target = Target.x86_64_linux := hX.target
  have hC : L.comps A.unit = program.composites := hX.comps
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, hvol, -⟩ := hc
  have hrd : ∀ off, 4 ∣ off → off + 4 ≤ 8 → ReadOK blk off 4 4 := fun off h4 hle =>
    ⟨by decide, hal, by simp [Block.isObject, hkd], by omega, hdv, h4, by decide, hvol⟩
  have hpv : ∀ (l₁ l₂ : SrcPos), pureVal ⟨L, A⟩ (zeroMem M bt 8)
      (.mk (.conv .assign (cI 0 l₁) false false []) tUInt .rvalue l₂) = some 0 := fun l₁ l₂ => by
    simp [pureVal, intConvKind, intTy, Expr.ty, QualType.ty, convInt, hT, QualType.quals]
    rfl
  refine exec_initZeros (lv := lv) htb hlv (by rw [hty]; rfl) (by simp) rfl
    (by rw [hty, hC, hT]; rfl) hb hal hsz ?_ h
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inr ⟨_, _, rfl, ⟨0, tUInt, 4, false, 4, by rw [hty, hC, hT]; rfl, by rw [hty, hC, hT]; rfl, rfl,
      by rw [hT]; rfl, hrd 0 (by decide) (by decide), by decide, by rw [hty, hC]; rfl⟩, hpv _ _⟩
  · exact .inr ⟨_, _, rfl, ⟨4, tUInt, 4, false, 4, by rw [hty, hC, hT]; rfl, by rw [hty, hC, hT]; rfl, rfl,
      by rw [hT]; rfl, hrd 4 (by decide) (by decide), by decide, by rw [hty, hC]; rfl⟩, hpv _ _⟩
end

end TrackerTheorems.Heapsort
