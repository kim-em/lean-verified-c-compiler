/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapFwd

/-!
# No undefined redex in the real run
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell}

/-- A read the view makes: of a live, volatile-free block, of bytes none
of which is indeterminate, through a name that is not volatile. -/
def ReadCell (X : Ctx) (V : Mem) (e : Ast.Expr) (pv : Ptr) (c : Chunk) (al : Nat) : Prop :=
  e.ty.quals.volatile = false ∧ ((∃ k, e.ty.ty = .int k) ∨ ∃ q, e.ty.ty = .pointer q) ∧
  ∃ b off ps, pv = .blk b off ps ∧ accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al) ∧
    (∀ t v p loc, (some e).bind (namedObj X) = some (t, v, p, loc) → v = false) ∧
    ∃ blk, V.blocks b = some blk ∧ blk.alive = true ∧ blockVolFree blk = true ∧
      ∀ i, i < c.size → blk.contents (off + i) ≠ .undef

/-- **The read of a partly evaluated lvalue conversion** (of the
fragment) is a `ReadCell`. -/
theorem PE.readCell {X : Ctx} {V : Mem} {e₀ e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {pv : Ptr}
    {fp : Footprint} (hpe : PE X V e₀ (.op (.conv .lvalue e cst fe rp) ty [.loc pv fp])) (hf : HFrag e) :
    ∃ c al, ReadCell X V e pv c al := by
  cases hpe with
  | load hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hdv, b', n, s, al, hb', ha, hc⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.var_cases with h | ⟨b, hb, h⟩ <;> cases h
    rw [hb] at hb'; cases hb'
    obtain ⟨blk, ints, hbk, hok, -, -⟩ := cellVal_some hc
    refine ⟨_, _, htv, .inl ⟨ik, htk⟩, b', 0, .whole, rfl, ha, by simpa using namedObj_var hdv, blk, hbk, hok.2.1,
      cellVal_nonvol hc hbk, fun i hi h => ?_⟩
    obtain ⟨x, hx⟩ := cellVal_byte hc hbk (i := i) (by simpa [Chunk.size] using hi)
    rw [Nat.zero_add, hx] at h; cases h
  | pload hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, hdv, b', al, ch, hb', hch, ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    rcases hk.var_cases with h | ⟨b, hb, h⟩ <;> cases h
    rw [hb] at hb'; cases hb'
    obtain ⟨blk, hbk, hok, hw⟩ := ptrCellAt_some hc
    have hsz : ch.size = 8 := by rcases hch with rfl | rfl <;> rfl
    exact ⟨_, _, htv, .inr ⟨q, htq⟩, b', 0, .whole, rfl, ha, by simpa using namedObj_var hdv, blk, hbk, hok.2.1,
      ptrCellAt_nonvol hc hbk, fun i hi => wholePtr_getBytes_ne_undef hw (by omega)⟩
  | dload hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, ps, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.deref_cases with h | ⟨kp, h, -⟩ | ⟨q, fp', hq, -, h⟩ <;> cases h
    rw [hp] at hq; cases hq
    obtain ⟨blk, ints, hbk, hok, -, -⟩ := cellValAt_some hc
    refine ⟨_, _, htv, .inl ⟨ik, htk⟩, b, off, ps, rfl, ha, by simpa using namedObj_volFree hvf, blk, hbk, hok.2.1,
      cellValAt_nonvol hc hbk, fun i hi h => ?_⟩
    obtain ⟨x, hx⟩ := cellValAt_byte hc hbk (i := i) (by simpa [Chunk.size] using hi)
    rw [hx] at h; cases h
  | mload hv hk =>
    obtain ⟨hit, hvf, b, off, ps, n, s, al, x, hp, ha, hc⟩ := mload_facts hv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.member_cases with h | ⟨ka, h, -⟩ | ⟨q, fp', hq, -, h⟩ <;> cases h
    rw [hp] at hq; cases hq
    obtain ⟨blk, ints, hbk, hok, -, -⟩ := cellValAt_some hc
    refine ⟨_, _, htv, .inl ⟨ik, htk⟩, b, off, ps, rfl, ha, by simpa using namedObj_volFree hvf, blk, hbk, hok.2.1,
      cellValAt_nonvol hc hbk, fun i hi h => ?_⟩
    obtain ⟨y, hy⟩ := cellValAt_byte hc hbk (i := i) (by simpa [Chunk.size] using hi)
    rw [hy] at h; cases h
  | mpload hv hk =>
    obtain ⟨hpt, hvf, b, off, ps, al, ch, q', hp, hch, ha, hc⟩ := mpload_facts hv
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    rcases hk.member_cases with h | ⟨ka, h, -⟩ | ⟨q₁, fp', hq, -, h⟩ <;> cases h
    rw [hp] at hq; cases hq
    obtain ⟨blk, hbk, hok, hw⟩ := ptrCellAt_some hc
    have hsz : ch.size = 8 := by rcases hch with rfl | rfl <;> rfl
    exact ⟨_, _, htv, .inr ⟨q, htq⟩, b, off, ps, rfl, ha, by simpa using namedObj_volFree hvf, blk, hbk, hok.2.1,
      ptrCellAt_nonvol hc hbk, fun i hi => wholePtr_getBytes_ne_undef hw (by omega)⟩
  | conv hk => simp [intConvKind] at hk

/-- The view's block `b` is `m'`'s with the same type, and a byte
indeterminate in `m'` is so in the view. -/
theorem HFwd.block_undef {m' : Mem} (hE : HCells m₀ E) (hF : HFwd m₀ E m') {b : BlockId} {blkV : Block}
    (hb : (hview m₀ E).blocks b = some blkV) :
    ∃ blk, m'.blocks b = some blk ∧ blk.ty = blkV.ty ∧ blk.alive = blkV.alive ∧
      ∀ j, blk.contents j = .undef → blkV.contents j = .undef := by
  rw [hview_blocks] at hb
  obtain ⟨blk₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases (hF.shape b).core with ⟨-, h₂⟩ | ⟨blk, blk', hb₁, h₂, -, -, hal, -, hct, hty⟩
  · rw [hb₀] at h₂; cases h₂
  rw [hb₀] at h₂; cases h₂
  refine ⟨blk, hb₁, hty, hal, fun j hj => ?_⟩
  rw [hct] at hj
  simp only [wblk]
  rcases wb_cases E b j (blk₀.contents j) with ⟨-, he⟩ | ⟨c, hcE, ⟨rfl, h1, h2⟩, -⟩
  · rw [he, hj]
  · exfalso
    obtain ⟨blk₂, hb₂, -, hw⟩ := ptrCellAt_some (hE c hcE).1
    rw [hb₀] at hb₂; cases hb₂
    exact wholePtr_getBytes_ne_undef hw (i := j - c.so) (by omega) (by rw [Nat.add_sub_cancel' h1]; exact hj)

/-- A real access through a related leaf resolves where the view's does. -/
theorem HFwd.leaf_resolve_inv {m' : Mem} (hF : HFwd m₀ E m') {p : Ptr} {b off : Nat} {ps : PtrSub}
    (hl : LeafRel E p (.blk b off ps)) (hb : m'.aliveB b = true) {n al : Nat} {b' : BlockId} {off' : Nat}
    (hr : m'.Resolve (m'.norm p) n al b' off') : b' = b ∧ off' = off := by
  rcases hl with rfl | ⟨c, hcE, rfl, he⟩
  · exact resolve_at_inv (by simpa [Mem.norm] using hr)
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact (hF.ptr c hcE).resolve_inv hb hr

/-- The nodes of a related tree, and of its operands, are the fragment's. -/
theorem RRel.nodes {x xv : RExpr} (h : RRel E x xv) {n : ExprNode} {ty : QualType} {ks : List RExpr}
    (hx : x = .op n ty ks) : HNode n ∧ ∀ k ∈ ks, ∀ n' ty' ks', k = .op n' ty' ks' → HNode n' := by
  subst hx
  cases h with
  | op hn hs =>
    refine ⟨hn, fun k hk n' ty' ks' he => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
    obtain ⟨k', -, hk'⟩ := hs.get hi
    subst he
    cases hk' with | op hn' _ => exact hn'

theorem not_hnode {n : ExprNode} (h : HNode n) (hn : ∀ ty cat loc, ¬ HFrag (.mk n ty cat loc)) : False := by
  obtain ⟨ty, cat, loc, hf⟩ := h; exact hn ty cat loc hf

/-- A redex of the fragment reading a target is an lvalue conversion. -/
theorem readTarget_frag {x xv : RExpr} (h : RRel E x xv) {t : QualType} {p : Ptr} (ht : readTarget x = some (t, p)) :
    ∃ e cst fe rp ty fp, x = .op (.conv .lvalue e cst fe rp) ty [.loc p fp] ∧ t = e.ty := by
  unfold readTarget at ht
  split at ht
  · simp only [Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨_, _, _, _, _, _, rfl, rfl⟩
  all_goals first
    | (exfalso; exact not_hnode (h.nodes rfl).1 (fun _ _ _ hf => by cases hf))
    | (simp at ht)

theorem accessed_frag {x xv : RExpr} (h : RRel E x xv) {t : QualType} {p : Ptr} {e' : Option Ast.Expr}
    (ht : accessed x = some (p, t, e')) :
    ∃ e cst fe rp ty fp, x = .op (.conv .lvalue e cst fe rp) ty [.loc p fp] ∧ t = e.ty ∧ e' = some e := by
  unfold accessed at ht
  split at ht
  · simp only [Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
  all_goals first
    | (exfalso; exact not_hnode (h.nodes rfl).1 (fun _ _ _ hf => by cases hf))
    | (simp at ht)

/-- **The fragment's lvalue conversion against the view's read.** -/
theorem lv_readCell {e₀ e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {p : Ptr} {fp : Footprint} {xv : RExpr}
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e₀ xv) (hrel : RRel E (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) xv) :
    ∃ pv c al, LeafRel E p pv ∧ ReadCell ⟨L, a⟩ (hview m₀ E) e pv c al := by
  cases hrel with | op hn hs =>
  cases hs with | cons h hs =>
  cases hs
  cases h with | loc hl =>
  obtain ⟨_, _, _, hf⟩ := hn
  cases hf with | conv _ hf =>
  obtain ⟨c, al, hc⟩ := PE.readCell hpe hf
  exact ⟨_, c, al, hl, hc⟩

theorem hnot_redUB (hE : HCells m₀ E) (hI : HInv m₀ E m) {e₀ : Ast.Expr} {x xv : RExpr}
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e₀ xv) (hrel : RRel E x xv) : ¬ RedUB ⟨L, a⟩ x m := by
  intro hu
  cases hu
  case placed =>
    exact ‹¬ ∃ _ _, _› (hfwd hE ((hI.hfwd hE).revealMore ‹Mem.RevealMore m _›) hpe hrel ‹RedInSlice _ _ x›)
  case picked =>
    have hrm : Mem.RevealMore m _ := ‹_›
    obtain ⟨t, p, c, al, hrt, ha, -, hsz, hres⟩ := ‹RedReadsPick _ _ _ x _ _ _›
    obtain ⟨e, cst, fe, rp, ty, fp, rfl, rfl⟩ := readTarget_frag hrel hrt
    obtain ⟨pv, c', al', hl, -, -, b, off, ps, rfl, ha', -, blkV, hbV, hal, -, hnu⟩ := lv_readCell hpe hrel
    rw [ha] at ha'; cases ha'
    have hF := (hI.hfwd hE).revealMore hrm
    obtain ⟨blk, hb, -, hal', hund⟩ := hF.block_undef hE hbV
    obtain ⟨rfl, rfl⟩ := hF.leaf_resolve_inv hl (by simp [Mem.aliveB, hb, hal', hal]) hres
    cases ‹Mem.PickAt _ _ _ _ _› with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hb] at hb₀; cases hb₀
      exact hnu i (by omega) (hund _ hu)
  case volObj =>
    have hbk := ‹m.blocks _ = some _›
    have hvt := ‹VolTouch _ _ _ _ _ _›
    obtain ⟨e₁, cst, fe, rp, ty, fp, rfl, rfl, he⟩ := accessed_frag hrel ‹accessed x = some _›
    cases he
    obtain ⟨pv, c', al', hl, -, -, b, off, ps, rfl, -, hnm, blkV, hbV, hal, hvf, -⟩ := lv_readCell hpe hrel
    have hF := hI.hfwd hE
    obtain ⟨blk', hb', hty, hal', -⟩ := hF.block_undef hE hbV
    obtain ⟨rfl, rfl⟩ := hF.leaf_resolve_inv hl (by simp [Mem.aliveB, hb', hal', hal]) ‹m.Resolve _ _ _ _ _›
    rw [hbk] at hb'
    obtain rfl := Option.some.inj hb'
    refine not_volTouch hnm ?_ hvt
    simp only [blockVolFree] at hvf ⊢
    rw [hty]; exact hvf
  case volAgg =>
    obtain ⟨e₁, cst, fe, rp, ty, fp, rfl, rfl, -⟩ := accessed_frag hrel ‹accessed x = some _›
    obtain ⟨pv, c', al', -, -, hty, -⟩ := lv_readCell hpe hrel
    have htc : (Ast.Expr.ty e₁).ty = .composite _ := ‹_›
    rcases hty with ⟨k, hk⟩ | ⟨q, hq⟩
    · rw [hk] at htc; cases htc
    · rw [hq] at htc; cases htc
  case volCplxLoad =>
    obtain ⟨pv, c', al', -, hnv, -⟩ := lv_readCell hpe hrel
    have hv : (Ast.Expr.ty _).quals.volatile = true := ‹_›
    rw [hnv] at hv; cases hv
  case nullptrAccess =>
    have hn : NullptrRedex x := ‹_›
    unfold NullptrRedex at hn
    split at hn
    · obtain ⟨pv, c', al', -, -, hty, -⟩ := lv_readCell hpe hrel
      rcases hty with ⟨k, hk⟩ | ⟨q, hq⟩
      · rw [hk] at hn; cases hn.2
      · rw [hq] at hn; cases hn.2
    · exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)
    · exact hn
  case bitField =>
    cases ‹BFRedex _ _ x›
    case load => exact not_hnode ((hrel.nodes rfl).2 _ (.head _) _ _ _ rfl) (fun _ _ _ hf => by cases hf)
    all_goals exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case volBitField =>
    have hba : bfAccessed x = some _ := ‹_›
    unfold bfAccessed at hba
    split at hba
    · exact not_hnode ((hrel.nodes rfl).2 _ (.head _) _ _ _ rfl) (fun _ _ _ hf => by cases hf)
    · exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)
    · exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)
    · exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)
    · cases hba
  case volVa =>
    have hva : (_, _) ∈ vaAccessed x := ‹_›
    unfold vaAccessed at hva
    split at hva
    all_goals first
      | (simp at hva; done)
      | exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case held =>
    obtain ⟨_, _, _, hf⟩ := (hrel.nodes rfl).1
    cases hf <;> simp_all [compoundLhs]
  case earlyRead =>
    obtain ⟨_, _, _, hf⟩ := (hrel.nodes rfl).1
    cases hf <;> simp_all [compoundLhs]
  case earlyVolObj =>
    obtain ⟨_, _, _, hf⟩ := (hrel.nodes rfl).1
    cases hf <;> simp_all [compoundLhs]
  case ptrToIntRange =>
    obtain ⟨_, _, _, hf⟩ := (hrel.nodes rfl).1
    cases hf with | conv hc _ => simp [HConv, intConvKind] at hc
  all_goals exact not_hnode (hrel.nodes rfl).1 (fun _ _ _ hf => by cases hf)

end

end VerifiedCC.Logic.VCG
