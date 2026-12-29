/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapDest
import TrackerTheorems.VCG.CompoundLt

/-!
# Compound assignments whose operands read through heap pointers

`lhs op= rhs;` (C17 6.5.16.2) with both operands of the fragment
(`HFrag`), which may read through the pointer cells `E`, `lhs` of an
integer type `intTy` admits (not `_Bool`) the view locates at a literal
(`litC`) block pointer: nautil.c's
shortprune `set1[i] &= set2[i];` and fmptn's `ADDELEMENT(fix, lab[i])`
(`fix[lab[i] >> 6] |= bit[lab[i] & 63];`), through cells that may hold an
uncommitted ambiguous `malloc` result. The operands run in the real
memory, their trees related (`RRel`) to partly evaluated trees of the
view (`hview`), as for `reach_assignH` (`HeapAssign.lean`); the node's
read, arithmetic and store (`Red.compound`) go through the real
location, which points to the view's object (`leafRel_ptrTo`). The read
through a still-uncommitted location records its choice (`Mem.LoadV`),
one of the run's memory steps (`MStep`); the store then commits nothing
new. The rules deliver `HInv` (and, from the destination rule, `HCells`
after the write when the destination block holds none of `E`'s cells),
not the choice made.

The read may be made early and held (`Red.compoundRead`) while `rhs`
still runs, only through a location that commits nothing (the read's
memory is the memory itself): an uncommitted ambiguous location is read
only by the node's own step. A held location stays settled (`Settled`)
through the rest of `rhs`'s steps.

The value read is the real memory's (`cellValAt`, a premise on `m₀`;
`HInv` keeps blocks); the right operand's value is the view's
(`pureVal`).

* `CpdH`: the premises. `CSH`: the forms of the evaluation.
* `step_CSH`, `step_CSH_exists`; `reach_compoundH`, `reach_compoundHStmt`.
* `reach_vcg_compoundHDest`: the statement into a destination block
  (`HeapDest`), the frame carried.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-- **A pointer whose commit changes nothing**: if ambiguous, its class
has a recorded choice. -/
def Settled (m : Mem) (p : Ptr) : Prop := ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → (m.choiceOf i).isSome

theorem Settled.commit_eq {m : Mem} {p : Ptr} (h : Settled m p) (c : Bool) : m.commit p c = m := by
  cases p with
  | amb b₁ b₂ i s =>
    have := h b₁ b₂ i s rfl
    cases hc : m.choiceOf i with
    | none => simp [hc] at this
    | some _ => simp [Mem.commit, hc]
  | _ => rfl

theorem Settled.of_commit_eq {m : Mem} {p : Ptr} (h : m.commit p true = m) : Settled m p := by
  rintro b₁ b₂ i s rfl
  cases hc : m.choiceOf i with
  | some _ => rfl
  | none =>
    have h₁ := PtrTo.choiceOf_commit_self (m := m) (b₁ := b₁) (b₂ := b₂) (s := s) hc
    rw [h, hc] at h₁; cases h₁

/-- A second commit to the upper block changes nothing. -/
theorem commit_commit_true (m : Mem) (p : Ptr) : (m.commit p true).commit p true = m.commit p true := by
  cases p with
  | amb b₁ b₂ i s =>
    cases hc : m.choiceOf i with
    | none =>
      have h₁ := PtrTo.choiceOf_commit_self (m := m) (b₁ := b₁) (b₂ := b₂) (s := s) hc
      have h₂ : ∀ m' : Mem, m'.choiceOf i = some true → m'.commit (.amb b₁ b₂ i s) true = m' := fun m' h => by
        simp [Mem.commit, h]
      exact h₂ _ h₁
    | some _ => simp [Mem.commit, hc]
  | _ => rfl

theorem Settled.heapFrame {m m' : Mem} {p : Ptr} (h : Settled m p) (hF : HeapFrame m m' []) : Settled m' p := by
  intro b₁ b₂ i s he
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h b₁ b₂ i s he)
  simp [hF.choice_some hc]

theorem Settled.mStep {E : List HCell} {m m' : Mem} {p : Ptr} (h : Settled m p) (hs : MStep E m m') : Settled m' p := by
  rcases hs with rfl | ⟨c, -, rfl⟩
  · exact h
  · exact h.heapFrame (.commit m c.q)

/-- **`lhs op= rhs`, both of the fragment, which may read through the
cells `E` of `m₀`**: the view locates `lhs` at a pointer whose literal is
offset `off` of block `b`, a non-volatile slot of integer kind `kl` (of
a type `intTy` admits) holding `x` in `m₀`; `rhs` has the integer value
`y` in the view; the operation `o`, at the signedness and width the
arithmetic kind `k` gives (`arithIntOf`), with `ct` an integer type,
gives `z` (stored as `convInt T kl z`). -/
structure CpdH (X : Ctx) (m₀ : Mem) (E : List HCell) (lhs rhs : Ast.Expr) (o : ArithOp) (k : ArithKind)
    (ct : QualType) (tc fc : ConvKind) (b off n : Nat) (s : Bool) (al : Nat) (x y z : Int) (kl : IntKind) : Prop where
  lfrag : HFrag lhs
  loc : ∃ pv, locVal X (hview m₀ E) lhs = some pv ∧ litC (hview m₀ E) pv = .blk b off .whole
  vol : volFree X lhs = true
  ity : intTy lhs.ty = true
  kind : lhs.ty.ty = .int kl
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.int n s, al)
  slot : SlotAt m₀ b off n al
  cell : cellValAt m₀ b off n s al = some x
  cells : HCells m₀ E
  frag : HFrag rhs
  val : pureVal X (hview m₀ E) rhs = some y
  conv : intConvKind tc = true ∧ intConvKind fc = true
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧
    intArith o sg w (convInt X.L.target kc x) y = some z

/-- **A related location points to the view's object after its commit**
(as `leafRel_ptrTo`, in the committed memory): a pointer the memory
reads as the literal commits nothing; a cell's pointer is short of its
block's end (`HCells`). -/
theorem leafRel_commit_ptrTo {m₀ m : Mem} {E : List HCell} (hE : HCells m₀ E) (hI : HInv m₀ E m) {p pv : Ptr}
    (hl : LeafRel E p pv) {b : BlockId} {off : Nat} (hlit : litC (hview m₀ E) pv = .blk b off .whole) :
    PtrTo (m.commit p true) p b off := by
  rcases hl with rfl | ⟨c, hc, rfl, rfl⟩
  · have hlm : litC m p = .blk b off .whole := by
      rcases litC_eq_blk hlit with rfl | ⟨b₁, i, rfl, rfl, hci⟩
      · rfl
      · have hcm : m.choiceOf i = some true := hI.frame.choice_some (by rwa [hview_choiceOf] at hci)
        simp [litC, hcm]
    rw [commit_of_litC hlm]
    exact .inl (norm_of_litC hlm)
  · simp only [HCell.lit, litC_blk, Ptr.blk.injEq] at hlit
    obtain ⟨rfl, rfl, -⟩ := hlit
    obtain ⟨-, hP, ha, ho⟩ := (hI.cells hE) c hc
    exact hP.commit ha ho

section
variable {X : Ctx} {m₀ m : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind}
  {ct : QualType} {tc fc : ConvKind} {b off n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem CpdH.ty (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) :
    lhs.ty.quals.volatile = false ∧ kl ≠ .bool := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ity
  rw [h.kind] at htk; cases htk
  exact ⟨htv, hkb⟩

theorem CpdH.lhs_good (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) : Good X (hview m₀ E) lhs := by
  obtain ⟨pv, hpv, -⟩ := h.loc
  exact good_of_locVal hpv

theorem CpdH.rhs_good (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) : Good X (hview m₀ E) rhs :=
  .inl (by simp [h.val])

theorem CpdH.slotAt (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m) :
    SlotAt m b off n al := by
  obtain ⟨blk, hb, hok, hw⟩ := h.slot
  exact ⟨blk, by rw [hI.blocks]; exact hb, hok, hw⟩

theorem CpdH.cellAt (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m) :
    cellValAt m b off n s al = some x := by
  have := h.cell
  simpa only [cellValAt, hI.blocks] using this

/-- The left operand evaluated: a real location related to the view's,
whose literal is the object's. -/
theorem CpdH.lhs_done (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) {kl' klv : RExpr}
    (hrel : RRel E kl' klv) (hk : PE X (hview m₀ E) lhs klv) (hd : kl'.done.isSome) :
    ∃ p pv fp, Reads fp ∧ kl' = .loc p fp ∧ klv = .loc pv fp ∧ LeafRel E p pv ∧
      litC (hview m₀ E) pv = .blk b off .whole := by
  obtain ⟨pv, hpv, hlit⟩ := h.loc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc (hrel.done_of hd) (by simp [hpv])
  rw [hpv] at hq; cases hq
  cases hrel with
  | loc hl => exact ⟨_, _, fp, hf, rfl, rfl, hl, hlit⟩

theorem CpdH.rhs_done (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) {kr kv : RExpr}
    (hrel : RRel E kr kv) (hk : PE X (hview m₀ E) rhs kv) (hd : kr.done.isSome) :
    ∃ fp, Reads fp ∧ kr = .val (.int y) fp := by
  obtain ⟨v, fp, hv, hf, rfl⟩ := hk.done_val (hrel.done_of hd) (by simp [h.val])
  rw [h.val] at hv; cases hv
  cases hrel with
  | val _ => exact ⟨fp, hf, rfl⟩

/-- The real location, once evaluated, points to the object, and its
commit is one of the run's memory steps. -/
theorem CpdH.ptrTo (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {kl' klv : RExpr} (hrl : RRel E kl' klv) (hpl : PE X (hview m₀ E) lhs klv) {p : Ptr} {f : Footprint}
    (he : kl' = .loc p f) : PtrTo m p b off ∧ MStep E m (m.commit p true) := by
  subst he
  obtain ⟨p', pv, f', -, he, -, hl, hlit⟩ := h.lhs_done hrl hpl (by simp [RExpr.done])
  cases he
  exact leafRel_ptrTo h.cells hI hl hlit

theorem CpdH.aliveB (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m) :
    m.aliveB b = true := by
  obtain ⟨blk, hb, hok, -⟩ := h.slotAt hI
  simp [Mem.aliveB, hb, hok.2.1]

/-- **The node's step that makes a value**: the read through the real
location (committing it), the arithmetic, and the store. -/
theorem CpdH.red_val (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {kl' klv kr kv : RExpr} (hrl : RRel E kl' klv) (hpl : PE X (hview m₀ E) lhs klv)
    (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ ∃ p f₁, kl' = .loc p f₁ ∧ MStep E m (m.commit p true) ∧
      m' = setMem (m.commit p true) b off (cpdLBytes n (convInt X.L.target kl z)) ∧
      fp'.getLast? = some (cpdLTouch m lhs b off n s) := by
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  cases hred
  case compound =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    have hc₁ := ‹Conv _ _ _ tc _ _ _ _ _›
    have hc₂ := ‹Conv _ _ _ fc _ _ _ _ _›
    rw [h.acc] at hacc; cases hacc
    obtain ⟨p, pv, f₁, -, hkl, hklv, hlr, hlit⟩ := h.lhs_done hrl hpl (by simp [RExpr.done])
    obtain ⟨hp₁, -⟩ := RExpr.loc.inj hkl
    obtain rfl := hp₁.symm
    obtain ⟨f₂, -, hkr⟩ := h.rhs_done hrel hpv (by simp [RExpr.done])
    cases hkr
    obtain ⟨hP, hms⟩ := leafRel_ptrTo h.cells hI hlr hlit
    obtain ⟨hb', ho', rfl, rfl⟩ := hP.loadV_cellAt_inv (h.cellAt hI) hload
    obtain rfl := hb'.symm
    obtain rfl := ho'.symm
    rw [h.kind, hct] at hc₁ hc₂
    obtain ⟨rfl, hx⟩ := conv_int_inv htc hc₁
    cases hx
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨rfl, rfl⟩ := conv_int_inv hfc hc₂
    have hs₁ : SlotAt (m.commit p true) b off (Chunk.int n s).size al := by
      obtain ⟨blk, hb, hok, hw⟩ := h.slotAt hI
      exact ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, hok, hw⟩
    have hP₁ := leafRel_commit_ptrTo h.cells hI hlr hlit
    obtain ⟨-, -, rfl⟩ := store_ptrTo_inv hs₁ hP₁ (encode_int n s _) hst
    refine ⟨rfl, p, _, hkl, hms, ?_, by simp [cpdLTouch, Chunk.size]⟩
    rw [commit_commit_true]; rfl
  case fcompound => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hrl; done)
    | (cases hrl with | op hn _ => exact (not_hnode hn (fun _ _ _ hf => by cases hf)).elim)

/-- The node with its operands evaluated has a step, in any memory where
the object is a slot holding `x` that the real location points to, before
and after its commit. -/
theorem CpdH.red_exists (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' klv kr kv : RExpr} (hrl : RRel E kl' klv) (hpl : PE X (hview m₀ E) lhs klv) (hrel : RRel E kr kv)
    (hpv : PE X (hview m₀ E) rhs kv) (hdl : kl'.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hs : SlotAt m₁ b off n al) (hc : cellValAt m₁ b off n s al = some x)
    (hP : ∀ p f, kl' = .loc p f → PtrTo m₁ p b off ∧ PtrTo (m₁.commit p true) p b off) :
    ∃ v fp m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m₁ (.val v fp) m' := by
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  obtain ⟨p, pv, f₁, hf₁, rfl, -, -, -⟩ := h.lhs_done hrl hpl hdl
  obtain ⟨f₂, hf₂, rfl⟩ := h.rhs_done hrel hpv hdr
  obtain ⟨hP₀, hP₁⟩ := hP p f₁ rfl
  have hrd : Reads [(⟨false, b, off, (Chunk.int n s).size, false, false, MemberRepr m₁ b off lhs,
      touchKindAt m₁ b off (.int n s) lhs⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf₂ t (List.mem_filter.mp ht).1
  have hc₁ : Conv X.L.target (X.L.prog X.act.unit) (m₁.commit p true) tc lhs.ty.ty ct.ty (.int x)
      (m₁.commit p true) (.int (convInt X.L.target kc x)) := by
    rw [h.kind, hct]; exact conv_int htc x
  have hc₂ : Conv X.L.target (X.L.prog X.act.unit) (m₁.commit p true) fc ct.ty lhs.ty.ty (.int z)
      (m₁.commit p true) (.int (convInt X.L.target kl z)) := by
    rw [h.kind, hct]; exact conv_int hfc z
  have hs₁ : SlotAt (m₁.commit p true) b off (Chunk.int n s).size al := by
    obtain ⟨blk, hb, hok, hw⟩ := hs
    exact ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, hok, hw⟩
  exact ⟨_, _, _, .compound htv h.acc ⟨noConflict_reads (by simp [hf₁, hf₂]), conflict_reads hrd hrf⟩
    (hP₀.loadV_cellAt hc) hc₁ hk har hc₂ (store_ptrTo hs₁ hP₁ (encode_int n s _))
    (not_writeClash_reads (reads_append hf₁ hf₂) _)⟩

/-- The defer of a store whose step makes it. -/
theorem defer_eq_slot {m : Mem} {lhs : Ast.Expr} {b off n al : Nat} {s : Bool} {w : Int} (hs : SlotAt m b off n al)
    {blk₁ blk₂ : Block}
    (hb₁ : m.blocks (cpdLTouch m lhs b off n s).blk = some blk₁)
    (hb₂ : (setMem m b off (cpdLBytes n w)).blocks (cpdLTouch m lhs b off n s).blk = some blk₂) :
    (⟨(cpdLTouch m lhs b off n s).blk, (cpdLTouch m lhs b off n s).off,
        Mem.getBytes blk₂ (cpdLTouch m lhs b off n s).off (cpdLTouch m lhs b off n s).size,
        true⟩ : PendStore) = cpdLPend b off n w ∧
      (setMem m b off (cpdLBytes n w)).update (cpdLTouch m lhs b off n s).blk
        (Mem.setBytes blk₂ (cpdLTouch m lhs b off n s).off
          (Mem.getBytes blk₁ (cpdLTouch m lhs b off n s).off (cpdLTouch m lhs b off n s).size)) = m := by
  obtain ⟨blk, hb, -⟩ := hs
  simp only [cpdLTouch] at hb₁ hb₂ ⊢
  rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
  rw [setMem_blocks_self hb] at hb₂
  have hbe := Option.some.inj hb₂; subst hbe
  have hlen := cpdLBytes_length n w
  refine ⟨?_, ?_⟩
  · have := getBytes_setBytes_at blk off (cpdLBytes n w)
    rw [hlen] at this
    simp [cpdLPend, this]
  · exact setMem_revert hb hlen

/-- **The steps of the node**: the store, made or deferred (only through
a location that commits nothing, `Red.defer`), or the read made early and
held (only through a location that commits nothing). -/
theorem CpdH.red_node (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {kl' klv kr kv : RExpr} (hrl : RRel E kl' klv) (hpl : PE X (hview m₀ E) lhs klv)
    (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m r' m') :
    (∃ fp m₁, MStep E m m₁ ∧ r' = .val (.int (convInt X.L.target kl z)) fp ∧
        m' = setMem m₁ b off (cpdLBytes n (convInt X.L.target kl z))) ∨
      (∃ fp, r' = .pend (cpdLPend b off n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) ∨
      (∃ p f₁ blk, kl' = .loc p f₁ ∧ Settled m p ∧ m.blocks b = some blk ∧
        r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc p f₁, kr,
          .val (.agg (Mem.getBytes blk off n)) []] ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, p, f₁, -, hms, rfl, -⟩ := h.red_val hI hrl hpl hrel hpv hred
    exact .inl ⟨fp', _, hms, rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₂ v₀ fp₀ m₃ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, p', f₁, hkl, -, rfl, hl'⟩ := h.red_val hI hrl hpl hrel hpv hin
      obtain ⟨hp₁, -⟩ := RExpr.loc.inj hkl
      subst hp₁
      rw [hl'] at hlast
      cases hlast
      rw [hcm] at hb₂ ⊢
      obtain ⟨he, hm⟩ := defer_eq_slot (h.slotAt hI) hb₁ hb₂
      exact .inr (.inl ⟨fp₀, by simp only [rmwNode]; rw [he], hm⟩)
    | pendLift _ hk =>
      exfalso
      have hm := List.mem_of_getElem? hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he
      · exact hrl.not_pend he.symm
      · exact hrel.not_pend he.symm
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hm₁ := ‹_ = m›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨p, pv, f₁, -, hkl, -, hlr, hlit⟩ := h.lhs_done hrl hpl (by simp [RExpr.done])
      obtain ⟨hp₁, hf₁⟩ := RExpr.loc.inj hkl
      subst hp₁ hf₁
      rw [h.acc] at hacc
      simp only [Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨hP, -⟩ := leafRel_ptrTo h.cells hI hlr hlit
      obtain ⟨hb', ho', hmc, -⟩ := hP.loadV_cellAt_inv (h.cellAt hI) hload
      obtain rfl := hb'.symm
      obtain rfl := ho'.symm
      simp only [heldBytes, Option.some.injEq, Chunk.size] at hheld
      subst hheld
      exact .inr (.inr ⟨_, _, _, rfl, Settled.of_commit_eq (hmc.symm.trans hm₁), hblk, rfl, rfl⟩)
    all_goals first
      | (cases hrl; done)
      | (cases hrl with | op hn _ => exact (not_hnode hn (fun _ _ _ hf => by cases hf)).elim)
      | (simp [vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- A related tree has no call ready: calls are outside the fragment. -/
theorem RRel.not_callReadyIn {r rv : RExpr} (hrel : RRel E r rv) : ¬ CallReadyIn r := by
  rintro (⟨f, args, fty, gen, ty, kids, x, e', hp, -⟩ | ⟨b, args, nm, fe, ty, kids, x, e', -, hp, -⟩)
  · obtain ⟨rv₀, h₀, -⟩ := hrel.plugE hp
    cases h₀ with
    | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
  · obtain ⟨rv₀, h₀, -⟩ := hrel.plugE hp
    cases h₀ with
    | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)

/-- The node with its read held, whose location is settled, stepping to a
value: the step of the node at the memory itself (the bytes held are its
own), committing nothing. -/
theorem CpdH.red_val_held (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {p pv : Ptr} {f₁ : Footprint} {kr kv : RExpr} (hrl : RRel E (.loc p f₁) (.loc pv f₁))
    (hpl : PE X (hview m₀ E) lhs (.loc pv f₁)) (hst : Settled m p) (hrel : RRel E kr kv)
    (hpv : PE X (hview m₀ E) rhs kv) {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint}
    {m' : Mem} (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = setMem m b off (cpdLBytes n (convInt X.L.target kl z)) ∧
      fp'.getLast? = some (cpdLTouch m lhs b off n s) := by
  obtain ⟨blk₀, hb₀, hok, -⟩ := h.slotAt hI
  rw [hb] at hb₀; cases hb₀
  obtain ⟨hP, -⟩ := h.ptrTo hI hrl hpl rfl
  cases hred with
  | compoundHeld hl' ha' hres hb' hin =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨hb'', ho''⟩ := hP.resolve_inv (h.aliveB hI) hres
    obtain rfl := hb''.symm
    obtain rfl := ho''.symm
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes_at hb _ _ hok.2.2.2.1] at hin
    obtain ⟨rfl, p', f', hkl, -, rfl, hl⟩ := h.red_val hI hrl hpl hrel hpv hin
    obtain ⟨hp₁, -⟩ := RExpr.loc.inj hkl
    subst hp₁
    exact ⟨rfl, by rw [hst.commit_eq], hl⟩

/-- **The steps of the node with its read held**: the store, made or
deferred. -/
theorem CpdH.red_held (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {p pv : Ptr} {f₁ : Footprint} {kr kv : RExpr} (hrl : RRel E (.loc p f₁) (.loc pv f₁))
    (hpl : PE X (hview m₀ E) lhs (.loc pv f₁)) (hst : Settled m p) (hrel : RRel E kr kv)
    (hpv : PE X (hview m₀ E) rhs kv) {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧
        m' = setMem m b off (cpdLBytes n (convInt X.L.target kl z))) ∨
      (∃ fp, r' = .pend (cpdLPend b off n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val_held hI hrl hpl hst hrel hpv hb hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p' f ks m₂ v₀ fp₀ m₃ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val_held hI hrl hpl hst hrel hpv hb hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨he, hm⟩ := defer_eq_slot (h.slotAt hI) hb₁ hb₂
      exact .inr ⟨fp₀, by simp only [rmwNode]; rw [he], hm⟩
    | pendLift _ hk =>
      exfalso
      have hm := List.mem_of_getElem? hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he | he
      · cases he
      · exact hrel.not_pend he.symm
      · cases he
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact (hrel.not_callReadyIn ‹_›).elim
    all_goals first
      | (simp [compoundLhs, vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its read held has a step, in any memory where the slot
is one the location points to, before and after its commit, when the
bytes held are those of `x`. -/
theorem CpdH.red_exists_held (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool}
    {ty : QualType} {p pv : Ptr} {f₁ : Footprint} {kr kv : RExpr} (hrl : RRel E (.loc p f₁) (.loc pv f₁))
    (hpl : PE X (hview m₀ E) lhs (.loc pv f₁)) (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv)
    (hdr : kr.done.isSome) {bs : List AByte} (hbl : bs.length = n) (hbs : (intsOf bs).map (intOfBytes s) = some x)
    {m₁ : Mem} (hs : SlotAt m₁ b off n al) (hP : PtrTo m₁ p b off) (hP₁ : PtrTo (m₁.commit p true) p b off) :
    ∃ r' m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc p f₁, kr, .val (.agg bs) []]) m₁ r' m' := by
  obtain ⟨blk, hb, hok, hw⟩ := hs
  obtain ⟨f₂, -, rfl⟩ := h.rhs_done hrel hpv hdr
  have hc' := cellValAt_update_setBytes (s := s) (m := m₁) (b := b) hok hbl
  rw [hbs] at hc'
  have hsh : Shape m₁ (m₁.update b (Mem.setBytes blk off bs)) := Shape.update hb rfl rfl
  have hsh₁ : Shape (m₁.commit p true) ((m₁.update b (Mem.setBytes blk off bs)).commit p true) := hsh.commit p true
  obtain ⟨v, fp, m', hred⟩ := h.red_exists (fe := fe) (ty := ty) hrl hpl hrel hpv (by simp [RExpr.done])
    (by simp [RExpr.done]) (slotAt_update_setBytes hok hw off bs) hc'
    (fun p' f e => by cases e; exact ⟨hP.shape hsh, hP₁.shape hsh₁⟩)
  exact ⟨_, m', Red.compoundHeld (l := lhs) rfl h.acc
    (hP.resolve hb hok.2.1 hok.2.2.1 (by simpa [Chunk.size] using hok.2.2.2.1)
      (BlkAligned.aligned hb hok.2.2.2.2.1 hok.2.2.2.2.2.1)) hb hred⟩

/-- The real location's facts for the node: it points to the object in
`m`, and after its commit. -/
theorem CpdH.ptrTo₂ (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {kl' klv : RExpr} (hrl : RRel E kl' klv) (hpl : PE X (hview m₀ E) lhs klv) :
    ∀ p f, kl' = .loc p f → PtrTo m p b off ∧ PtrTo (m.commit p true) p b off := by
  intro p f e; subst e
  obtain ⟨p', pv, f', -, he, -, hl, hlit⟩ := h.lhs_done hrl hpl (by simp [RExpr.done])
  obtain ⟨hp, -⟩ := RExpr.loc.inj he
  subst hp
  exact ⟨(leafRel_ptrTo h.cells hI hl hlit).1, leafRel_commit_ptrTo h.cells hI hl hlit⟩

/-- **The node is not undefined.** -/
theorem CpdH.not_redUB (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {kl' klv kr kv : RExpr} (hrl : RRel E kl' klv) (hpl : PE X (hview m₀ E) lhs klv)
    (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m := by
  have hcell := h.cellAt hI
  have hslot := h.slotAt hI
  have hal := h.aliveB hI
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  have hP := h.ptrTo₂ hI hrl hpl
  intro hu
  cases hu with
  | placed hrm hs hn =>
    have hsh := Shape.revealMore hrm
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hrl hpl hrel hpv (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (slotAt_revealMore hrm hslot) (cellValAt_revealMore hrm hcell)
      (fun p f e => ⟨(hP p f e).1.shape hsh, (hP p f e).2.shape (hsh.commit p true)⟩)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    cases kl' <;> cases kr <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    have hsh := Shape.revealMore hrm
    obtain ⟨hb', ho'⟩ := ((hP _ _ rfl).1.shape hsh).resolve_inv (by rw [hsh.alive]; exact hal) hres
    obtain rfl := hb'.symm
    obtain rfl := ho'.symm
    have hc := cellValAt_revealMore hrm hcell
    obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
      rw [hx'] at hu; cases hu
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    cases kl' <;> cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hb', ho'⟩ := (hP _ _ rfl).1.resolve_inv hal hres
    obtain rfl := hb'.symm
    obtain rfl := ho'.symm
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (hslot.nonvol hb₁) hvt
  | fcompoundBack hfs =>
    obtain ⟨-, ⟨fk, f, hct', -⟩, -⟩ := hfs
    rw [hct] at hct'; cases hct'
  | nullptrAccess hn => cases kl' <;> cases kr <;> simp [NullptrRedex] at hn
  | bfFcompoundBack => cases hrl with | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
  | bitField _ hbf =>
    cases hbf <;> (cases hrl with | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf))
  | volBitField hba =>
    unfold bfAccessed at hba
    split at hba <;> (rename_i heq; simp only [RExpr.op.injEq, reduceCtorEq, false_and, and_false,
      ExprNode.compoundAssign.injEq, List.cons.injEq] at heq)
    · obtain ⟨-, -, rfl, -⟩ := heq
      cases hrl with | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
    · cases hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    have hsh := Shape.revealMore hrm
    obtain ⟨m₂, v₂, hl₂⟩ := (((hP _ _ rfl).1.shape hsh).loadV_cellAt (cellValAt_revealMore hrm hcell)).toLoad
    exact hno ⟨_, _, _, _, hl₂⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨ik, htk', -, -⟩ := intTy_ty h.ity
    have hacc' := h.acc
    simp only [volAccessOf, htk'] at hacc
    rw [hacc'] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨hb', ho', -⟩ := (hP _ _ rfl).1.load_inv hal hload
    obtain rfl := hb'.symm
    obtain rfl := ho'.symm
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (hslot.nonvol hblk) hvt
  | volAgg hacc _ _ htc =>
    cases kl' <;> cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [h.kind] at htc
  | volVa hva => cases kl' <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem CpdH.not_redUB_held (h : CpdH X m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {p pv : Ptr} {f₁ : Footprint} {kr kv : RExpr} (hrl : RRel E (.loc p f₁) (.loc pv f₁))
    (hpl : PE X (hview m₀ E) lhs (.loc pv f₁)) (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv)
    {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m := by
  have hcell := h.cellAt hI
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some hcell
  rw [hb] at hb₀; cases hb₀
  have hP := h.ptrTo₂ hI hrl hpl p f₁ rfl
  intro hu
  cases hu with
  | placed hrm hs hn =>
    have hsh := Shape.revealMore hrm
    exact hn (h.red_exists_held hrl hpl hrel hpv (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      (slotAt_revealMore hrm (h.slotAt hI)) (hP.1.shape hsh) (hP.2.shape (hsh.commit p true)))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hl' ha' hres hb' hu' =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨hb'', ho''⟩ := hP.1.resolve_inv (h.aliveB hI) hres
    obtain rfl := hb''.symm
    obtain rfl := ho''.symm
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes_at hb _ _ hok.2.2.2.1] at hu'
    exact h.not_redUB hI hrl hpl hrel hpv hu'

theorem not_exprConflict_cpdH {L : Linked} {a : Act} {nd : ExprNode} {ty : QualType} {kl klv kr kv : RExpr}
    (hrl : RRel E kl klv) (hpl : PE ⟨L, a⟩ (hview m₀ E) lhs klv) (hrel : RRel E kr kv)
    (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv) : ¬ ExprConflict (.op nd ty [kl, kr]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [kl, kr], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hrl.reads hpl
      · exact hrel.reads hpv
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hrl.not_exprConflict hpl ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hrel.not_exprConflict hpv ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_heldH {L : Linked} {a : Act} {nd : ExprNode} {ty : QualType} {p : Ptr} {f : Footprint}
    {kr kv : RExpr} {v : Val} (hf : Reads f) (hrel : RRel E kr kv) (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv) :
    ¬ ExprConflict (.op nd ty [.loc p f, kr, .val v []]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_triple hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨kr', hp', -⟩ | ⟨_, hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [.loc p f, kr, .val v []], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl | rfl
      · exact hf
      · exact hrel.reads hpv
      · exact reads_nil
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · cases (plug_loc hp').1
  · exact hrel.not_exprConflict hpv ⟨n', ty', kids, _, _, hp', hc⟩
  · cases (plug_val hp').1

end

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind}
  {ct : QualType} {tc fc : ConvKind} {b off n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem CpdH.inert_node (h : CpdH ⟨L, a⟩ m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {kl' klv kr kv : RExpr} (hrl : RRel E kl' klv)
    (hpl : PE ⟨L, a⟩ (hview m₀ E) lhs klv) (hrel : RRel E kr kv) (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) := by
  obtain ⟨htv, -⟩ := h.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by cases kl' <;> cases kr <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all
    notVolRMWRedex := by cases kl' <;> cases kr <;> simp [VolRMWRedex, htv]
    notUB := h.not_redUB hI hrl hpl hrel hpv
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists hrl hpl hrel hpv (hs.1 _ (by simp)) (hs.1 _ (by simp)) (h.slotAt hI)
        (h.cellAt hI) (h.ptrTo₂ hI hrl hpl)
      exact ⟨_, _, hred⟩ }

theorem CpdH.inert_held (h : CpdH ⟨L, a⟩ m₀ E lhs rhs o k ct tc fc b off n s al x y z kl) (hI : HInv m₀ E m)
    {fe : Bool} {ty : QualType} {p pv : Ptr} {f₁ : Footprint} {kr kv : RExpr} (hrl : RRel E (.loc p f₁) (.loc pv f₁))
    (hpl : PE ⟨L, a⟩ (hview m₀ E) lhs (.loc pv f₁)) (hrel : RRel E kr kv) (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv)
    {blk : Block} (hb : m.blocks b = some blk) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) := by
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some (h.cellAt hI)
  rw [hb] at hb₀; cases hb₀
  have hP := h.ptrTo₂ hI hrl hpl p f₁ rfl
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB_held hI hrl hpl hrel hpv hb
    slice := fun hs => h.red_exists_held hrl hpl hrel hpv (hs.1 _ (by simp)) (by simp [Mem.getBytes])
      (by simp [hi, hx]) (h.slotAt hI) hP.1 hP.2 }

theorem inert_pendCpd {n al : Nat} {w : Int} {e : RExpr} (hs : SlotAt m b off n al) :
    Inert L a m (.pend (cpdLPend b off n w) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b off n al → ∃ r' m', Red ⟨L, a⟩ (.pend (cpdLPend b off n w) e) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [cpdLPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hs))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hs }

theorem red_pendCpd {n al : Nat} {w : Int} {e r' : RExpr} {m' : Mem} (hs : SlotAt m b off n al)
    (hred : Red ⟨L, a⟩ (.pend (cpdLPend b off n w) e) m r' m') :
    r' = e ∧ m' = setMem m b off (cpdLBytes n w) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hs
    simp only [cpdLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', cpdLPend]⟩

end

/-! ### The evaluation -/

/-- **A step of a position of a related tree** (`RRel.step`), with the
memory step it makes (`MStep`). -/
theorem RRel.stepM {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell} (hE : HCells m₀ E) (hI : HInv m₀ E m)
    {e : Ast.Expr} {r rv : RExpr} (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) {r₀ x r' : RExpr}
    (hp : Plug r r₀ x r') {m' : Mem} (hr : Red ⟨L, a⟩ r₀ m x m') :
    ∃ rv', PE ⟨L, a⟩ (hview m₀ E) e rv' ∧ RRel E r' rv' ∧ W rv' < W rv ∧ HInv m₀ E m' ∧ MStep E m m' := by
  obtain ⟨rv₀, h₀, ex, back⟩ := hrel.plugE hp
  obtain ⟨_, hpa⟩ := ex rv₀
  obtain ⟨e₀, he₀, -⟩ := plug_PE hpa hpe
  obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI he₀ h₀ hr
  obtain ⟨rv', hpb, hr'⟩ := back hx
  obtain ⟨e₁, he₁, bk⟩ := plug_PE hpb hpe
  obtain ⟨-, hx₁, hw⟩ := red_PE he₁ hrv
  exact ⟨rv', bk hx₁, hr', plug_W hpb hw, hm.hInv hI, hm⟩

/-- **The forms of a compound assignment's evaluation**, of node `nd`,
in real memories of the run: the source, the node with its operands
related to the view's, the node with its read held through a settled
location, the pending store, and the value with its bytes written. -/
inductive CSH (L : Linked) (a : Act) (m₀ : Mem) (E : List HCell) (nd : ExprNode) (lhs rhs : Ast.Expr)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b off n : Nat) (w : Int) : RExpr → Mem → Prop
  | src : CSH L a m₀ E nd lhs rhs ty cat loc b off n w (.src (.mk nd ty cat loc)) m₀
  | node {m kl klv kr kv} : HInv m₀ E m → RRel E kl klv → PE ⟨L, a⟩ (hview m₀ E) lhs klv → RRel E kr kv →
      PE ⟨L, a⟩ (hview m₀ E) rhs kv → CSH L a m₀ E nd lhs rhs ty cat loc b off n w (.op nd ty [kl, kr]) m
  | held {m p pv f₁ kr kv blk} : HInv m₀ E m → RRel E (.loc p f₁) (.loc pv f₁) →
      PE ⟨L, a⟩ (hview m₀ E) lhs (.loc pv f₁) → Settled m p → RRel E kr kv → PE ⟨L, a⟩ (hview m₀ E) rhs kv →
      m₀.blocks b = some blk →
      CSH L a m₀ E nd lhs rhs ty cat loc b off n w (.op nd ty [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m
  | pend {m fp} : HInv m₀ E m → CSH L a m₀ E nd lhs rhs ty cat loc b off n w (.pend (cpdLPend b off n w) (.val (.int w) fp)) m
  | done {m fp} : HInv m₀ E m → CSH L a m₀ E nd lhs rhs ty cat loc b off n w (.val (.int w) fp) (setMem m b off (cpdLBytes n w))

section
variable {L : Linked} {a : Act} {m₀ : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind}
  {ct : QualType} {tc fc : ConvKind} {b off n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

/-- **The steps of the evaluation.** -/
theorem step_CSH {E' : EnvSpec} {log : List Event} (ha : CpdH ⟨L, a⟩ m₀ E lhs rhs o k ct tc fc b off n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (h : CSH L a m₀ E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n (convInt L.target kl z) r m')
    (hd : r.done = none) {ec : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm ec) {l : Option Event}
    {st : State} (hs : Step L E' log (.expr r ec kc a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec kc a stk m'' ∧
      CSH L a m₀ E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n (convInt L.target kl z) r' m'' ∧
      cpdLW lhs rhs r' < cpdLW lhs rhs r := by
  cases h with
  | src =>
    have hin : Inert L a m₀ (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) :=
      inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.refl m₀ E) (.src ha.lfrag) (.src ha.lhs_good) (.src ha.frag) (.src ha.rhs_good),
        by simp [cpdLW, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node m kl' klv kr kv hI hrl hpl hrel hpv =>
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) r₀ x r' →
        Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hI hrl hpl hrel hpv
      · exact hrl.inert_at ha.cells hI hpl hp'
      · exact hrel.inert_at ha.cells hI hpv hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) r₀ x r' →
        Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hI hrl hpl hrel hpv
      · exact hrl.inert_ret ha.cells hI hpl hp'
      · exact hrel.inert_ret ha.cells hI hpv hp'
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_cpdH hrl hpl hrel hpv) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hI hrl hpl hrel hpv hred with ⟨fp, m₁, hms, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ |
        ⟨p, f₁, blk, rfl, hst, hb, rfl, rfl⟩
      · exact ⟨.done (hms.hInv hI), by simp [cpdLW]⟩
      · exact ⟨.pend hI, by simp [cpdLW]⟩
      · obtain ⟨p', pv, f', -, he, rfl, -, -⟩ := ha.lhs_done hrl hpl (by simp [RExpr.done])
        obtain ⟨hp₁, hf₁⟩ := RExpr.loc.inj he
        subst hp₁ hf₁
        refine ⟨.held hI hrl hpl hst hrel hpv (by rw [← hI.blocks]; exact hb), ?_⟩
        simp [cpdLW]; omega
    · obtain ⟨klv', hpl', hrl', hlt, hI'⟩ := hrl.step ha.cells hI hpl hp' hred
      refine ⟨.node hI' hrl' hpl' hrel hpv, ?_⟩
      have h₁ := hrl.W_eq
      have h₂ := hrl'.W_eq
      simp [cpdLW]; omega
    · obtain ⟨kv', hpv', hrel', hlt, hI'⟩ := hrel.step ha.cells hI hpv hp' hred
      refine ⟨.node hI' hrl hpl hrel' hpv', ?_⟩
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      simp [cpdLW]; omega
  | @held m p pv f₁ kr kv blk hI hrl hpl hst hrel hpv hb₀ =>
    have hb : m'.blocks b = some blk := by rw [hI.blocks]; exact hb₀
    have hf₁ : Reads f₁ := by simpa [RExpr.touched] using hrl.reads hpl
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_held hI hrl hpl hrel hpv hb
      · exact hrl.inert_at ha.cells hI hpl hp'
      · exact hrel.inert_at ha.cells hI hpv hp'
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc p f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_held hI hrl hpl hrel hpv hb
      · exact hrl.inert_ret ha.cells hI hpl hp'
      · exact hrel.inert_ret ha.cells hI hpv hp'
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_heldH hf₁ hrel hpv) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · rcases ha.red_held hI hrl hpl hst hrel hpv hb hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done hI, by simp [cpdLW]⟩
      · exact ⟨.pend hI, by simp [cpdLW]⟩
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
    · obtain ⟨kv', hpv', hrel', hlt, hI', hms⟩ := hrel.stepM ha.cells hI hpv hp' hred
      refine ⟨.held hI' hrl hpl (hst.mStep hms) hrel' hpv' hb₀, ?_⟩
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      simp [cpdLW]; omega
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @pend m fp hI =>
    have hsl := ha.slotAt hI
    have hpos : ∀ r₀ x₀ r', Plug (.pend (cpdLPend b off n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m' r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact inert_pendCpd hsl
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (cpdLPend b off n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m' r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact inert_pendCpd hsl
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd hsl hred
      exact ⟨.done hI, by simp [cpdLW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_CSH_exists {E' : EnvSpec} {log : List Event}
    (ha : CpdH ⟨L, a⟩ m₀ E lhs rhs o k ct tc fc b off n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} {w : Int}
    (h : CSH L a m₀ E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n w r m')
    (hd : r.done = none) {ec : ExprCont} {kc : Cont} {stk : List Frame} :
    ∃ st, Step L E' log (.expr r ec kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node m kl' klv kr kv hI hrl hpl hrel hpv =>
    have hnc := not_exprConflict_cpdH (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty) hrl hpl hrel hpv
    cases hdl : kl'.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrl.exists_red ha.cells hI hpl hdl
      exact step_of_red hnc hb (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrel.exists_red ha.cells hI hpv hdr
        exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨_, _, _, hred⟩ := ha.red_exists (fe := fe) (ty := ty) hrl hpl hrel hpv (by simp [hdl]) (by simp [hdr])
          (ha.slotAt hI) (ha.cellAt hI) (ha.ptrTo₂ hI hrl hpl)
        exact step_of_red hnc rfl .here hred
  | @held m p pv f₁ kr kv blk hI hrl hpl hst hrel hpv hb₀ =>
    have hb : m'.blocks b = some blk := by rw [hI.blocks]; exact hb₀
    have hf₁ : Reads f₁ := by simpa [RExpr.touched] using hrl.reads hpl
    have hnc := not_exprConflict_heldH (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty)
      (p := p) (v := .agg (Mem.getBytes blk off n)) hf₁ hrel hpv
    cases hdr : kr.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hbi, hred⟩ := hrel.exists_red ha.cells hI hpv hdr
      exact step_of_red hnc hbi (.kid (i := 1) rfl hp) hred
    | some _ =>
      obtain ⟨blk₀, ints, hb₁, hok, hi, hx⟩ := cellValAt_some (ha.cellAt hI)
      rw [hb] at hb₁; cases hb₁
      have hP := ha.ptrTo₂ hI hrl hpl p f₁ rfl
      obtain ⟨_, _, hred⟩ := ha.red_exists_held (fe := fe) (ty := ty) (bs := Mem.getBytes blk off n) hrl hpl hrel hpv
        (by simp [hdr]) (by simp [Mem.getBytes]) (by simp [hi, hx]) (ha.slotAt hI) hP.1 hP.2
      exact step_of_red hnc rfl .here hred
  | @pend m fp hI =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slotAt hI
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [cpdLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### The Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {M : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind}
  {ct : QualType} {tc fc : ConvKind} {b off n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}
  {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **A compound assignment whose operands may read through heap
pointers** evaluates silently to the value it stores, written into a real memory
of the run. -/
theorem reach_compoundH (hIK : IKeep I K) (ha : CpdH ⟨L, a⟩ M E lhs rhs o k ct tc fc b off n s al x y z kl)
    {ec : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) ec kc a stk M, log))
    (hk : ∀ M' fp, HInv M E M' →
      I (.expr (.val (.int (convInt L.target kl z)) fp) ec kc a stk
        (setMem M' b off (cpdLBytes n (convInt L.target kl z))), log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int (convInt L.target kl z)) fp) ec kc a stk
        (setMem M' b off (cpdLBytes n (convInt L.target kl z))), log)) :
    Reach (openLTS L E') I W Q
      (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) ec kc a stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) ec kc a stk M)
    rfl (CSH L a M E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n (convInt L.target kl z))
    (cpdLW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    cases h with
    | src => exact Kept.refl _
    | node hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | held hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | pend hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | done hI' =>
      exact Kept.blocks_congr (setMem_blocks_congr hI'.blocks b off _) (by rw [setMem_next, setMem_next, hI'.next])
        (Kept.setMem hK _ _)
  · intro r m' h hd; exact step_CSH_exists ha h hd
  · intro r m' h hd l st hs; exact step_CSH ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done hI'' => exact hk _ _ hI'' hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement** `lhs op= rhs;`. -/
theorem reach_compoundHStmt (hIK : IKeep I K) (ha : CpdH ⟨L, a⟩ M E lhs rhs o k ct tc fc b off n s al x y z kl)
    {kc : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc a stk M, log))
    (h : ∀ M', HInv M E M' →
      I (.stmt .null kc a stk (setMem M' b off (cpdLBytes n (convInt L.target kl z))), log) →
      Reach (openLTS L E') I W Q (.stmt .null kc a stk (setMem M' b off (cpdLBytes n (convInt L.target kl z))), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc a stk M, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_compoundH hIK ha notAsm_discard hK hI₀ fun M' _ hI' hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h M' hI')

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {kc : Cont} {stk : List Frame}

/-- **No slot of the frame is in a destination block**, so a write there
keeps cells held in slots (the `HCells` implication of the rules). -/
theorem FrB.dest_ne_slot (hF : FrB heap L m₀ A S M) {b : BlockId} (hd : HeapDest m₀ M b) {s : Slot}
    (hs : s ∈ flat S) : s.b ≠ b := by
  rcases hd with hh | hb
  · exact hF.heap_ne hh s hs
  · have := hF.slot_ge hs; intro e; subst e; bomega

/-- **`lhs op= rhs;` into a destination block, `lhs` and `rhs` of the
fragment, which may read through the heap pointer cells `E`** (shortprune's
`set1[i] &= set2[i];`, fmptn's `fix[lab[i] >> 6] |= bit[lab[i] & 63];`):
the view locates `lhs` (of a type `intTy` admits) at offset `off` of
`b`, an integer slot of `M` holding `x`, and evaluates `rhs` to the integer `y`; `b` is a `HeapDest`.
`M₁` is the memory just before the byte write, a real memory of the run
(`HInv`; not the choice made), equal to `M` but for its choices, as the
entry memory `m₀'` is to `m₀`, the same choices `f` keeping every raw
entry (`some v`) of `m₀`'s table; the continuation runs at the memory after
the write, with the frame written on both sides, the protected blocks'
bound, the destination kept, and the cells in the written memory when
`b` holds none of them. -/
theorem reach_vcg_compoundHDest (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr}
    {E : List HCell} (hE : HCells M E) (hl : HFrag lhs) {pv : Ptr} (hloc : locVal ⟨L, A⟩ (hview M E) lhs = some pv)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) pv = .blk b off .whole) (hvol : volFree ⟨L, A⟩ lhs = true)
    (hit : intTy lhs.ty = true) {kl : IntKind} (hkd : lhs.ty.ty = .int kl) {n : Nat} {sg : Bool} {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int n sg, al))
    (hs : SlotAt M b off n al) {x : Int} (hx : cellValAt M b off n sg al = some x) (hd : HeapDest m₀ M b)
    (hf : HFrag rhs) {y : Int} (hv : pureVal ⟨L, A⟩ (hview M E) rhs = some y)
    {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
    (hcv : intConvKind tc = true ∧ intConvKind fc = true) {z : Int}
    (har : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧ intArith o sg w (convInt L.target kc x) y = some z)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      FrB heap L (setMem m₀' b off (cpdLBytes n (convInt L.target kl z))) A S
        (setMem M₁ b off (cpdLBytes n (convInt L.target kl z))) →
      (∀ b', K b' → b' < (setMem m₀' b off (cpdLBytes n (convInt L.target kl z))).next) →
      HeapDest (setMem m₀' b off (cpdLBytes n (convInt L.target kl z)))
        (setMem M₁ b off (cpdLBytes n (convInt L.target kl z))) b →
      ((∀ c ∈ E, c.sb ≠ b) → HCells (setMem M₁ b off (cpdLBytes n (convInt L.target kl z))) E) →
      I (.stmt .null kc A stk (setMem M₁ b off (cpdLBytes n (convInt L.target kl z))), log) →
      Reach (openLTS L E') I W Q (.stmt .null kc A stk (setMem M₁ b off (cpdLBytes n (convInt L.target kl z))), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc A stk M, log) := by
  have ha : CpdH ⟨L, A⟩ M E lhs rhs o k ct tc fc b off n sg al x y z kl :=
    ⟨hl, ⟨pv, hloc, hlit⟩, hvol, hit, hkd, hacc, hs, hx, hE, hf, hv, hcv, har⟩
  refine reach_compoundHStmt hIK ha hKb hI fun M₁ hI₁ hI' => ?_
  obtain ⟨m₀', hF', hm, hn, f, hM, h₀⟩ := hF.heapInv hI₁
  -- The raw choices kept: `HInv.mono` from `M`, whose table is the entry memory's (`FrB.choice`).
  have hq : ∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
      ∀ i v, m₀.ambChoice i = some v → f i = some v :=
    ⟨f, hM, h₀, fun i v hv => by
      have h' := hI₁.mono i v (by rw [hF.choice.1]; exact hv)
      rw [hM] at h'; exact h'⟩
  have hd₁ : HeapDest m₀' M₁ b := hd.heapInv hI₁ hn
  exact h m₀' M₁ hF' hm hn hI₁ hq (hF'.setMemDest hd₁ _ off) (by simpa [hn] using hK) (hd₁.setMem b off _)
    (fun hne => (hI₁.cells hE).setMem hne) hI'

end

end VerifiedCC.Logic.VCG
