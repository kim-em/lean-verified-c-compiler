/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapSim

/-!
# Progress of the real run

Every redex of the fragment whose view twin is partly evaluated has a
real step, in any memory whose blocks read as the first memory's
(`HFwd`: one with more addresses revealed, `HFwd.revealMore`).
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **A memory for progress**: its blocks read as `m₀`'s, and the
cells' pointers point where they did, and a class `m₀` committed to its
upper block is so committed in it. -/
structure HFwd (m₀ : Mem) (E : List HCell) (m₁ : Mem) : Prop where
  shape : ∀ b, ShapeLE m₁ m₀ b
  ptr : ∀ c ∈ E, PtrTo m₁ c.q c.b c.off
  choice : ∀ i, m₀.choiceOf i = some true → m₁.choiceOf i = some true

theorem Shape.revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) : Shape m m₁ := by
  induction h with
  | refl => exact .refl _
  | step hr _ ih => exact (Shape.reveal hr).trans ih
  | dead hr _ ih => exact (Shape.revealDead hr).trans ih

theorem HInv.hfwd {m₀ m : Mem} {E : List HCell} (hI : HInv m₀ E m) (hE : HCells m₀ E) : HFwd m₀ E m :=
  ⟨fun b => ShapeLE.of_eq (by simp [shapeOf, hI.blocks]), fun c hc => ((hI.cells hE) c hc).2.1,
    fun _ hc => hI.frame.choice_some hc⟩

theorem HFwd.revealMore {m₀ m m₁ : Mem} {E : List HCell} (h : HFwd m₀ E m) (hr : Mem.RevealMore m m₁) :
    HFwd m₀ E m₁ :=
  ⟨fun b => (shapeLE_revealMore hr b).trans (h.shape b), fun c hc => (h.ptr c hc).shape (Shape.revealMore hr),
    fun i hc => (ChoiceT.of_eq (choice_revealMore hr).1 (choice_revealMore hr).2 i).mpr (h.choice i hc)⟩

section
variable {m₀ m₁ : Mem} {E : List HCell}

theorem HFwd.cellValAt_view (h : HFwd m₀ E m₁) {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hc : cellValAt (hview m₀ E) b off n s al = some v) : cellValAt m₁ b off n s al = some v := by
  exact cellValAt_le (h.shape b) (cellValAt_hview hc)

/-- A pointer read in the view is one in `m₁`, related. -/
theorem HFwd.ptrCellAt_view (h : HFwd m₀ E m₁) (hE : HCells m₀ E) {b : BlockId} {off al : Nat} {pv : Ptr}
    (hc : ptrCellAt (hview m₀ E) b off al = some pv) : ∃ p, ptrCellAt m₁ b off al = some p ∧ LeafRel E p pv := by
  rcases ptrCellAt_hview (fun c hc => (hE c hc).1) hc with h' | ⟨c, hcE, -, -, rfl, h'⟩
  · exact ⟨pv, ptrCellAt_le (h.shape b) h', .inl rfl⟩
  · exact ⟨c.q, ptrCellAt_le (h.shape b) h', .inr ⟨c, hcE, rfl, rfl⟩⟩

theorem HFwd.leaf_loadV_cellAt (h : HFwd m₀ E m₁) {p : Ptr} {b off : Nat} {ps : PtrSub}
    (hl : LeafRel E p (.blk b off ps)) {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hc : cellValAt m₁ b off n s al = some v) : ∃ m', m₁.LoadV (.int n s) al p b off m' (.int v) := by
  rcases hl with rfl | ⟨c, hcE, rfl, he⟩
  · exact ⟨_, loadV_cellAt hc⟩
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact ⟨_, (h.ptr c hcE).loadV_cellAt hc⟩

theorem HFwd.leaf_loadV_ptrCellAt (h : HFwd m₀ E m₁) {p : Ptr} {b off : Nat} {ps : PtrSub}
    (hl : LeafRel E p (.blk b off ps)) {c : Chunk} (hch : c = .ptr ∨ c = .fnPtr) {al : Nat} {q : Ptr}
    (hc : ptrCellAt m₁ b off al = some q) : ∃ m', m₁.LoadV c al p b off m' (.ptr q) := by
  rcases hl with rfl | ⟨c', hcE, rfl, he⟩
  · exact ⟨_, loadV_ptrCellAt hch hc⟩
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact ⟨_, (h.ptr c' hcE).loadV_ptrCellAt hch hc⟩

/-- A view block is a block of `m₁` with the same size, alignment,
liveness, kind and type. -/
theorem HFwd.blk (h : HFwd m₀ E m₁) {b : BlockId} {blkV : Block} (hb : (hview m₀ E).blocks b = some blkV) :
    ∃ blk, m₁.blocks b = some blk ∧ blk.size = blkV.size ∧ blk.align = blkV.align ∧ blk.alive = blkV.alive ∧
      blk.kind = blkV.kind := by
  rw [hview_blocks] at hb
  obtain ⟨blk₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases (h.shape b).core with ⟨-, h₂⟩ | ⟨blk, blk', hb₁, h₂, e1, e2, e3, e4, -, -⟩
  · rw [hb₀] at h₂; cases h₂
  · rw [hb₀] at h₂; cases h₂
    exact ⟨blk, hb₁, e1, e2, e3, e4⟩

/-- An address a view block has, its block of `m₁` has. -/
theorem HFwd.blk_addr (h : HFwd m₀ E m₁) {b : BlockId} {blkV blk : Block} (hb : (hview m₀ E).blocks b = some blkV)
    (hb₁ : m₁.blocks b = some blk) : ∀ x, blkV.addr = some x → blk.addr = some x := by
  rw [hview_blocks] at hb
  obtain ⟨blk₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
  intro x hx; exact (h.shape b).addr hb₁ hb₀ x hx

/-- A view block aligned to `al` is so in `m₁`. -/
theorem HFwd.blkAligned (h : HFwd m₀ E m₁) {b : BlockId} {blkV blk : Block} (hb : (hview m₀ E).blocks b = some blkV)
    (hb₁ : m₁.blocks b = some blk) (he : blk.align = blkV.align) {al : Nat} (ha : BlkAligned blkV al) :
    BlkAligned blk al := by
  rcases ha with ha | ⟨x, hx, ha⟩
  · exact .inl (by rw [he]; exact ha)
  · exact .inr ⟨x, h.blk_addr hb hb₁ x hx, ha⟩

/-- **A related leaf is aligned in `m₁` where the view's pointer is**,
for the alignment `castPtr` checks on the view's (`castPtr_cases`): a
block pointer of a live block aligned to `al` at a multiple of it, or an
ambiguity and `al = 1`. A leaf that is not a cell's is the view's
pointer itself, in a block of `m₁` keeping the view block's recorded
alignment and any address already known in the view (`HFwd.blkAligned`;
an address unknown in the view may be revealed in `m₁`). A cell's real
pointer `c.q` points to the cell's literal block and offset in `m₁`
(`HFwd.ptr`): with that block live, its normalized pointer is the literal
location itself, or an unresolved ambiguity at offset 0 whose location
is its upper block's start, the literal's (`PtrTo.aligned`; `Mem.Aligned`
depends only on the location). The premise is the view's `castPtr`
alignment evidence. So the third disjunct of `Conv.ptrToPtr`, which an
explicit cast removing a qualifier from an object pointee needs (C17
6.3.2.3p7; a cast from `void *` takes the `fromVoidPtr` disjunct
instead), holds of the real pointer when it holds of the view's. -/
theorem HFwd.leaf_aligned (h : HFwd m₀ E m₁) {p pv : Ptr} (hl : LeafRel E p pv) {al : Nat}
    (hc : (∃ b off ps blk, pv = .blk b off ps ∧ (hview m₀ E).blocks b = some blk ∧ blk.alive = true ∧
        al ∣ off ∧ BlkAligned blk al) ∨ (∃ b₁ b₂ i s, pv = .amb b₁ b₂ i s ∧ al = 1)) :
    Mem.Aligned m₁ (m₁.norm p) al := by
  rcases hc with ⟨b, off, ps, blkV, rfl, hbV, hal, hd, ha⟩ | ⟨b₁, b₂, i, s, rfl, rfl⟩
  · obtain ⟨blk, hb, -, e2, e3, -⟩ := h.blk hbV
    have hA : Mem.Aligned m₁ (.blk b off ps) al := BlkAligned.aligned hb (h.blkAligned hbV hb e2 ha) hd
    rcases hl with rfl | ⟨c, hcE, rfl, he⟩
    · simpa [Mem.norm] using hA
    · simp only [HCell.lit, Ptr.blk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact (h.ptr c hcE).aligned (by simp [Mem.aliveB, hb, e3, hal]) hA
  · exact Mem.aligned_one _ _

/-- **Pointer arithmetic the view makes on a related leaf** has a real step. -/
theorem HFwd.leaf_ptrAdd (h : HFwd m₀ E m₁) {p q : Ptr}
    (hl : LeafRel E p q) {k : Int} {pv : Ptr}
    (hadd : addPtr (hview m₀ E) q k = some pv) : ∃ p', m₁.PtrAdd (m₁.norm p) k p' := by
  obtain ⟨b, off, ps, blkV, he, hbV, hal, hob, hoff, h0, h1, rfl⟩ := addPtr_some hadd
  obtain ⟨blk, hb, e1, -, e3, e4⟩ := h.blk hbV
  have hal' : blk.alive = true := by rw [e3]; exact hal
  have hob' : blk.isObject = true := by simpa [Block.isObject, e4] using hob
  rcases litC_eq_blk he with rfl | ⟨b₁, j, rfl, rfl, hcj⟩
  rotate_left
  · -- an ambiguity committed to its upper block in `m₀`, which the view inherits
    -- (`hview_choiceOf`) and `HFwd.choice` carries into `m₁`
    rcases hl with rfl | ⟨c, -, -, hc⟩
    · have hcm : m₁.choiceOf j = some true := h.choice j (by rwa [hview_choiceOf] at hcj)
      have hlm : litC m₁ (.amb b₁ b j ps) = .blk b 0 ps := by simp [litC, hcm]
      rw [norm_of_litC hlm]
      exact ⟨_, .blk hb hal' hob' (by omega) h0 (by rw [e1]; exact h1)⟩
    · simp [HCell.lit] at hc
  clear he
  rcases hl with rfl | ⟨c, hcE, rfl, he⟩
  · exact ⟨_, .blk hb hal' hob' (by rw [e1]; exact hoff) h0 (by rw [e1]; exact h1)⟩
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact (h.ptr c hcE).ptrAdd_exists hb hal' hob' (by rw [e1]; exact hoff) h0 (by rw [e1]; exact h1)

/-- **The decay the view makes of a related leaf** resolves in `m₁`. -/
theorem HFwd.leaf_decay (h : HFwd m₀ E m₁) {p : Ptr} {b : BlockId} (hl : LeafRel E p (.blk b 0 .whole))
    {blkV : Block} (hbV : (hview m₀ E).blocks b = some blkV) {n al : Nat} (hok : DecayOK blkV n al) :
    m₁.Resolve (m₁.norm p) n al b 0 := by
  obtain ⟨blk, hb, e1, e2, e3, e4⟩ := h.blk hbV
  have hal' : blk.alive = true := by rw [e3]; exact hok.1
  have hob' : blk.isObject = true := by simpa [Block.isObject, e4] using hok.2.1
  have hA : Mem.Aligned m₁ (.blk b 0 .whole) al := BlkAligned.aligned hb (h.blkAligned hbV hb e2 hok.2.2.2) (Nat.dvd_zero _)
  rcases hl with rfl | ⟨c, hcE, rfl, he⟩
  · exact .blk hb hal' hob' (by rw [e1]; simpa using hok.2.2.1) hA
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, ho, -⟩ := he
    have hP := h.ptr c hcE
    rw [← ho] at hP
    exact hP.resolve hb hal' hob' (by rw [e1]; simpa using hok.2.2.1) hA

end

section
variable {L : Linked} {a : Act} {m₀ m₁ : Mem} {E : List HCell}

theorem RRel.done_of {k kv : RExpr} (h : RRel E k kv) (hd : k.done.isSome) : kv.done.isSome := by
  rw [← h.done_eq]; exact hd

/-- **Progress**: a redex of the slice whose view twin is partly
evaluated has a real step in `m₁`. -/
theorem hfwd (hE : HCells m₀ E) (hF : HFwd m₀ E m₁) {e₀ : Ast.Expr} {x xv : RExpr}
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e₀ xv) (hrel : RRel E x xv)
    (hs : RedInSlice L.target (L.enums a.unit) x) : ∃ x' m', Red ⟨L, a⟩ x m₁ x' m' := by
  cases hpe with
  | src => cases hrel; simp [RedInSlice] at hs
  | val => cases hrel <;> simp [RedInSlice] at hs
  | ptr => cases hrel <;> simp [RedInSlice] at hs
  | loc => cases hrel <;> simp [RedInSlice] at hs
  | dloc => cases hrel <;> simp [RedInSlice] at hs
  | mloc => cases hrel <;> simp [RedInSlice] at hs
  | sloc => cases hrel <;> simp [RedInSlice] at hs
  | @load r t l cst fe rp ty cat loc kv hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := hs.1 _ (.head _)
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    have hrv : readVal _ _ _ _ = some v := hv
    obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · cases h; simp [RExpr.done] at hd
    · rw [hb] at hb'; cases hb'
      cases h with | loc hl =>
      obtain ⟨m', hld⟩ := hF.leaf_loadV_cellAt hl (hF.cellValAt_view (cellValAt_of_cellVal hc))
      exact ⟨_, _, .load htv ha hld (not_writeClash_reads reads_nil _)⟩
  | @pload r t l cst fe rp ty cat loc kv hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := hs.1 _ (.head _)
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, b', al, _, hb', hch, ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · cases h; simp [RExpr.done] at hd
    · rw [hb] at hb'; cases hb'
      cases h with | loc hl =>
      obtain ⟨p', hc', -⟩ := hF.ptrCellAt_view hE hc
      obtain ⟨m', hld⟩ := hF.leaf_loadV_ptrCellAt hl hch hc'
      exact ⟨_, _, .load htv ha hld (not_writeClash_reads reads_nil _)⟩
  | dload hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := hs.1 _ (.head _)
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, ps, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.deref_cases with rfl | ⟨kp, rfl, hkp⟩ | ⟨q, fp, hq, hf, rfl⟩
    · cases h; simp [RExpr.done] at hd
    · cases h; simp [RExpr.done] at hd
    · rw [hp] at hq; cases hq
      cases h with | loc hl =>
      obtain ⟨m', hld⟩ := hF.leaf_loadV_cellAt hl (hF.cellValAt_view hc)
      exact ⟨_, _, .load htv ha hld (not_writeClash_reads hf _)⟩
  | arith hv ha hb =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks with | cons h₂ hks =>
    cases hks
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hta, htb, s, w, x, y, hk, hx, hy, hxy⟩ := pureVal_arith_inv hv
    obtain ⟨x', f₁, hx', hf₁, rfl⟩ := ha.done_val (h₁.done_of (hs.1 _ (.head _))) (by simp [hx])
    obtain ⟨y', f₂, hy', hf₂, rfl⟩ := hb.done_val (h₂.done_of (hs.1 _ (.tail _ (.head _)))) (by simp [hy])
    rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
    cases h₁; cases h₂
    exact ⟨_, _, .arith hk (noConflict_reads (by simp [hf₁, hf₂])) hxy⟩
  | cmp hv ha hb =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks with | cons h₂ hks =>
    cases hks
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hk, hta, htb, x, y, hx, hy, hxy⟩ := pureVal_cmp_inv hv
    obtain ⟨x', f₁, hx', hf₁, rfl⟩ := ha.done_val (h₁.done_of (hs.1 _ (.head _))) (by simp [hx])
    obtain ⟨y', f₂, hy', hf₂, rfl⟩ := hb.done_val (h₂.done_of (hs.1 _ (.tail _ (.head _)))) (by simp [hy])
    cases h₁; cases h₂
    exact ⟨_, _, .cmpInt hk (noConflict_reads (by simp [hf₁, hf₂]))⟩
  | unary hv ha =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hta, s, w, x, hk', hx, hxv⟩ := pureVal_unary_inv hv
    obtain ⟨x', f₁, hx', hf₁, rfl⟩ := ha.done_val (h₁.done_of (hs.1 _ (.head _))) (by simp [hx])
    rw [hx] at hx'; cases hx'
    cases h₁
    exact ⟨_, _, .unary hk' hxv⟩
  | logNot hv ha =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hta, x, hx, hxv⟩ := pureVal_logNot_inv hv
    obtain ⟨x', f₁, hx', hf₁, rfl⟩ := ha.done_val (h₁.done_of (hs.1 _ (.head _))) (by simp [hx])
    cases h₁
    exact ⟨_, _, .logNot (t := x' != 0) (by simp [truth])⟩
  | @conv k e₁ cst fe rp ty cat loc ke hk₁ hv he =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    obtain ⟨x', f₁, hx', hf₁, rfl⟩ := he.done_val (h₁.done_of (hs.1 _ (.head _))) (by simp [hx])
    cases h₁
    refine ⟨_, _, .conv (.int ?_ (k₁ := ie) ?_ (k₂ := k₂) ?_)⟩
    · revert hk₁; cases k <;> simp [intConvKind]
    · simp [Ast.Expr.ty] at hie ⊢; simp [hie, intKindIn]
    · simp [htk, intKindIn]
  | ptrAdd hv ha hi =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks with | cons h₂ hks =>
    cases hks
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨q, n, hq, hn, hadd⟩ := ptrVal_add_inv hp
    obtain ⟨q', f₁, hq', hf₁, rfl⟩ := ha.done_ptr (h₁.done_of (hs.1 _ (.head _))) (by simp [hq])
    obtain ⟨n', f₂, hn', hf₂, rfl⟩ := hi.done_val (h₂.done_of (hs.1 _ (.tail _ (.head _)))) (by simp [hn])
    rw [hq] at hq'; cases hq'; rw [hn] at hn'; cases hn'
    cases h₁ with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl =>
    cases h₂
    obtain ⟨p', hpa⟩ := hF.leaf_ptrAdd hl hadd
    exact ⟨_, _, .ptrAdd (noConflict_reads (by simp [hf₁, hf₂])) hpa⟩
  | deref hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨q, hq⟩ := isSome_iff'.mp hv
    obtain ⟨q', f₁, -, -, rfl⟩ := hk.done_ptr (h₁.done_of (hs.1 _ (.head _))) (by simp [hq])
    cases h₁ with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl => exact ⟨_, _, .deref⟩
  | @decay a₁ cst fe rp ty cat loc kv hv hk =>
    cases hrel with | op hn hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨_, _, hf⟩ := hn
    cases hf with | conv _ hf =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    have hd : decayPtr ⟨L, a⟩ (hview m₀ E) a₁ = some p := by simpa [ptrVal] using hp
    rcases decayPtr_some hd with ⟨r, t, l, b, blk, rfl, hrt, hb, hbk, hok, rfl⟩ |
      ⟨r, tv, lv, c, i, t, l, b, blk, rfl, hrt, hb, hmp, hbk, hok, rfl⟩ | ⟨s, t, l, b, blk, rfl, -⟩
    · rcases hk.var_cases with rfl | ⟨b', hb', rfl⟩
      · cases h₁; exact absurd (hs.1 _ (.head _)) (by simp [RExpr.done])
      · rw [hb] at hb'; cases hb'
        cases h₁ with | loc hl =>
        have hres := hF.leaf_decay hl hbk hok
        rw [decayExtent_var L a (hview m₀ E) m₁ hrt] at hres
        exact ⟨_, _, .arrayDecay rfl hres⟩
    · rcases hk.member_cases with rfl | ⟨ka', rfl, -⟩ | ⟨q, fp, hq, -, rfl⟩
      · cases h₁; exact absurd (hs.1 _ (.head _)) (by simp [RExpr.done])
      · cases h₁; exact absurd (hs.1 _ (.head _)) (by simp [RExpr.done])
      · rw [locVal_member, locVal_var hb] at hq
        simp only [Option.bind_some, hmp, Option.some.injEq] at hq
        subst hq
        cases h₁ with | loc hl =>
        have hres := hF.leaf_decay hl hbk hok
        rw [decayExtent_member L a (hview m₀ E) m₁ hrt] at hres
        exact ⟨_, _, .arrayDecay rfl hres⟩
    · cases hf
  | ptrDiff => cases hrel with | op hn _ => obtain ⟨_, _, hf⟩ := hn; cases hf
  | member hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨q, hq⟩ := isSome_iff'.mp hv
    obtain ⟨q₀, hq₀, hm⟩ := locVal_member_inv hq
    obtain ⟨b, off, ps, mb, sz, blk, rfl, hmb, hsz, hle, hb, hal, hob, hin, rfl⟩ := memberPtr_some hm
    obtain ⟨q', f₁, hq', -, rfl⟩ := hk.done_loc (h₁.done_of (hs.1 _ (.head _))) (by simp [hq₀])
    rw [hq₀] at hq'; cases hq'
    cases h₁ with | loc hl =>
    obtain ⟨pS, hpS⟩ := hF.leaf_ptrAdd hl (k := (sz : Int)) (addPtr_of_le hb hal hob hin)
    obtain ⟨pO, hpO⟩ := hF.leaf_ptrAdd hl (k := (mb.offset : Int)) (addPtr_of_le hb hal hob (by omega))
    exact ⟨_, _, .member hmb hsz hpS hle hpO⟩
  | mload hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := hs.1 _ (.head _)
    obtain ⟨hit, -, b, off, ps, n, s, al, x, hp, ha, hc⟩ := mload_facts hv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · cases h; simp [RExpr.done] at hd
    · cases h; simp [RExpr.done] at hd
    · rw [hp] at hq; cases hq
      cases h with | loc hl =>
      obtain ⟨m', hld⟩ := hF.leaf_loadV_cellAt hl (hF.cellValAt_view hc)
      exact ⟨_, _, .load htv ha hld (not_writeClash_reads hf _)⟩
  | mpload hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := hs.1 _ (.head _)
    obtain ⟨hpt, -, b, off, ps, al, ch, pv, hp, hch, ha, hc⟩ := mpload_facts hv
    obtain ⟨q', htq, htv⟩ := ptrTy_ty hpt
    rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · cases h; simp [RExpr.done] at hd
    · cases h; simp [RExpr.done] at hd
    · rw [hp] at hq; cases hq
      cases h with | loc hl =>
      obtain ⟨p', hc', -⟩ := hF.ptrCellAt_view hE hc
      obtain ⟨m', hld⟩ := hF.leaf_loadV_ptrCellAt hl hch hc'
      exact ⟨_, _, .load htv ha hld (not_writeClash_reads hf _)⟩
  | @addrOf a₁ ty cat loc ka hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h₁ hks =>
    cases hks
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    have hl : locVal ⟨L, a⟩ (hview m₀ E) a₁ = some p := by simpa [ptrVal] using hp
    obtain ⟨q', f₁, -, -, rfl⟩ := hk.done_loc (h₁.done_of (hs.1 _ (.head _))) (by simp [hl])
    cases h₁ with
    | loc _ => exact ⟨_, _, .addrOf⟩
  | pconv hv hk =>
    cases hrel with | op hn hks =>
    obtain ⟨_, _, hf⟩ := hn
    cases hf with | conv hc _ =>
    cases hks with | cons h hks =>
    cases hks
    have hd := h.done_of (hs.1 _ (.head _))
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    simp only [ptrVal] at hp
    split at hp
    · rename_i p₀ hp₀
      obtain ⟨q', fp, hq', -, rfl⟩ := hk.done_ptr hd (by simp [hp₀])
      rw [hp₀] at hq'; cases hq'
      cases h with
      | val hnp => exact absurd rfl (hnp _)
      | ptr hl =>
        obtain ⟨-, q₀, q, -, hq, hcc⟩ := castPtr_cases hp
        refine ⟨_, _, .conv (.ptrToPtr hq ?_)⟩
        rcases hcc with h₁ | h₁ | h₁ | h₁
        · exact .inr (.inl h₁)
        · exact .inl h₁
        · exact .inr (.inr (hF.leaf_aligned hl (.inl h₁)))
        · exact .inr (.inr (hF.leaf_aligned hl (.inr h₁)))
    · cases hp
  | pnull hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := h.done_of (hs.1 _ (.head _))
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    rcases (ptrVal_null_inv hp).2 with hq | ⟨-, h0, -⟩
    · obtain ⟨q', fp, -, -, rfl⟩ := hk.done_ptr hd (by simp [hq])
      cases h with
      | val hnp => exact absurd rfl (hnp _)
      | ptr _ => exact ⟨_, _, .conv .nullPtr⟩
    · obtain ⟨v, fp, hv', -, rfl⟩ := hk.done_val hd (by simp [h0])
      rw [h0] at hv'; cases hv'
      cases h with
      | val _ => exact ⟨_, _, .conv .nullInt⟩
  | pcast hv hk =>
    cases hrel with | op _ hks =>
    cases hks with | cons h hks =>
    cases hks
    have hd := h.done_of (hs.1 _ (.head _))
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hq, hcs⟩ := ptrVal_cast_inv hp
    obtain ⟨q₀, hq₀, htc⟩ := castSameB_iff hcs
    obtain ⟨q', fp, -, -, rfl⟩ := hk.done_ptr hd (by simp [hq])
    cases h with
    | val hnp => exact absurd rfl (hnp _)
    | ptr _ => exact ⟨_, _, .conv (.castPtr hq₀ htc)⟩

end

end VerifiedCC.Logic.VCG
