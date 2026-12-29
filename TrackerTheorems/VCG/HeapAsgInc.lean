/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAsgCmp

/-!
# `*(O ± I) = R`, `I` a `++`/`--` of a heap element, through heap pointers

nauty's refine (naugraph.c:316, `workperm[bucket[count[i]]++] = lab[i];`)
stores into one heap array at an index read and incremented in another.
This is `reach_vcg_asgIncHeap`'s `*(O ± I) = R` (`IncAsg.lean`), there
with `I` the `++`/`--` of a frame slot's variable, here with `I` the
`++`/`--` of an lvalue `lv` of the fragment (`HFrag`) located in the view
(`hview`) at an integer slot of a block `bI`, and with `O`, `lv` and `R`
reading through the pointer cells `E`: the trees run in the real memory,
related (`RRel`) to partly evaluated trees of the view, as for
`reach_cmpAsgH` (`HeapAsgCmp.lean`).

The operands of `O ± I` are unsequenced, as are `*(O ± I)` and `R`. `I`'s
node loads through the real location (recording the choice of a still
uncommitted class, its `MStep` component) and stores the updated
integer (`I`'s value is the old one for a postfix `I`, C17 6.5.2.4p2), at
once or deferred (`Red.defer`, only once the location is settled); the
pending store lifts past the pointer step, the dereference and the
assignment (`Red.pendLift`). So `O` and `R` may step before `I`'s store,
while it is pending and after it: the forms are indexed by whether it is
made (`d`, `IAH.bse`), and `O`'s and `R`'s values agree in the views
before and after it (`IAH.OK.agO`, `agR`), their reads avoiding `bI` in
the view (`avO`, `avR`). `R` is the elaborated right operand, the
assignment's conversion included (C17 6.5.16.1p2), and the assignment's
node stores its converted value into offset `off` of `b ≠ bI`, at once
or deferred; two pending stores fire
in either order, into distinct blocks, so the writes commute. A class
with no choice yet is committed by the pointer step that moves its
pointer (`Mem.commitAdd`), by a member designation through it
(`Red.member`, whose `commitAdd` moves by the composite's size even for
a member at offset 0), or, for a subscript at zero displacement, by a
load or store through a location still carrying the unchosen
ambiguity; a class
chosen earlier (through this or another pointer of the class) leaves the
location settled.

* `IAH`: the syntax and numbers. `IAH.OK`: the premises at the entry
  memory `M`.
* `IFH`, `PVH`, `PFH`, `LVH`, `DFH`, `AFH`: the forms of `I`, of `O ± I`,
  of `*(O ± I)` and of the assignment.
* `reach_asgIncH`: the expression, into a memory with `HInv` relative to
  both stores applied to `M`, factored (`HInv.of_setMem`, twice) as both
  stores applied to a memory with `HInv` relative to `M`.
* `reach_asgIncHStmt`: the statement. `reach_vcg_asgIncHDest`: into two
  destination blocks (`HeapDest`), the frame carried, with `HCells` after
  the writes when no cell is in `b`. The choice made is not given.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-- The syntax and numbers of `*(O ± I) = R`, `I` the `++`/`--`
`.incDec pre inc lv k ct fe`: `lv`'s object is offset `offI` of block
`bI`, an integer slot (`nI` bytes, signedness `sI`, alignment `alI`, kind
`kl`) holding `x`, the arithmetic giving `r`; `O`'s view value `pO`,
moved by `I`'s value scaled by `sz`, is the object assigned, offset `off`
of block `b` (`n`, `sg`, `al` its integer access); `v` is `R`'s view
value. -/
structure IAH where
  O : Ast.Expr
  R : Ast.Expr
  lv : Ast.Expr
  pre : Bool
  inc : Bool
  k : ArithKind
  ct : QualType
  fe : Bool
  tyI : QualType
  catI : ValueCat
  locI : SrcPos
  sz : Nat
  sub : Bool
  tP : QualType
  catP : ValueCat
  locP : SrcPos
  sb : Bool
  tL : QualType
  lL : SrcPos
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  bI : BlockId
  offI : Nat
  nI : Nat
  sI : Bool
  alI : Nat
  x : Int
  r : Int
  kl : IntKind
  pO : Ptr
  b : BlockId
  off : Nat
  n : Nat
  sg : Bool
  al : Nat
  v : Int

namespace IAH
variable (S : IAH)

/-- `I`. -/
abbrev I : Ast.Expr := .mk (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI S.catI S.locI
/-- `O ± I`. -/
abbrev P : Ast.Expr := .mk (.ptrAdd S.O S.I S.sz S.sub) S.tP S.catP S.locP
/-- `*(O ± I)`. -/
abbrev Lx : Ast.Expr := .mk (.deref S.P S.sb) S.tL .lvalue S.lL
/-- `*(O ± I) = R`. -/
abbrev A : Ast.Expr := .mk (.assign S.Lx S.R) S.ty S.cat S.loc
/-- `I`'s value. -/
abbrev vI (T : Target) : Int := incVal T S.pre S.kl S.x S.r
/-- The byte offset `O ± I` moves `O`'s value by. -/
abbrev kI (T : Target) : Int := (if S.sub then -S.vI T else S.vI T) * S.sz
/-- `I`'s stored bytes. -/
abbrev bsI (T : Target) : List AByte := cpdLBytes S.nI (convInt T S.kl S.r)
/-- The assignment's stored bytes. -/
abbrev bs : List AByte := (bytesOfInt S.n S.v).map AByte.int
/-- The memory after `I`'s store. -/
abbrev mI (T : Target) (m : Mem) : Mem := VerifiedCC.Logic.setMem m S.bI S.offI (S.bsI T)
/-- The memory after both stores. -/
abbrev mIA (T : Target) (m : Mem) : Mem := VerifiedCC.Logic.setMem (S.mI T m) S.b S.off S.bs

end IAH

/-- **The premises of `*(O ± I) = R`** at entry memory `M` and cells `E`. -/
structure IAH.OK (L : Linked) (a : Act) (M : Mem) (E : List HCell) (S : IAH) : Prop where
  cells : HCells M E
  lfrag : HFrag S.lv
  lloc : ∃ pv, locVal ⟨L, a⟩ (hview M E) S.lv = some pv ∧ litC (hview M E) pv = .blk S.bI S.offI .whole
  lvol : volFree ⟨L, a⟩ S.lv = true
  lity : intTy S.lv.ty = true
  lkind : S.lv.ty.ty = .int S.kl
  lacc : accessOf L.target (L.enums a.unit) S.lv.ty = some (.int S.nI S.sI, S.alI)
  lslot : SlotAt M S.bI S.offI S.nI S.alI
  lcell : cellValAt M S.bI S.offI S.nI S.sI S.alI = some S.x
  arith : ∃ kc sg w, S.ct.ty = .int kc ∧ arithIntOf S.k = some (sg, w) ∧
    intArith (if S.inc then .add else .sub) sg w (convInt L.target kc S.x) 1 = some S.r
  lne : ∀ c ∈ E, c.sb ≠ S.bI
  ofrag : HFrag S.O
  optr : ptrVal ⟨L, a⟩ (hview M E) S.O = some S.pO
  add : addPtr (hview M E) S.pO (S.kI L.target) = some (.blk S.b S.off .whole)
  ne : S.b ≠ S.bI
  vol : volFree ⟨L, a⟩ S.Lx = true
  ity : intTy S.tL = true
  acc : accessOf L.target (L.enums a.unit) S.tL = some (.int S.n S.sg, S.al)
  slot : SlotAt M S.b S.off S.n S.al
  rfrag : HFrag S.R
  rval : pureVal ⟨L, a⟩ (hview M E) S.R = some S.v
  agO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ (hview (S.mI L.target M) E) (hview M E) e₀
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (hview (S.mI L.target M) E) (hview M E) e₀
  avO : LoadsAvoid ⟨L, a⟩ (hview M E) S.bI S.O
  avR : LoadsAvoid ⟨L, a⟩ (hview M E) S.bI S.R

namespace IAH
variable (S : IAH)

/-- `I`'s pending store. -/
abbrev iP (T : Target) : PendStore := cpdLPend S.bI S.offI S.nI (convInt T S.kl S.r)
/-- The assignment's pending store. -/
abbrev aP : PendStore := asgLPend S.b S.off S.bs
/-- The memory after the assignment's store. -/
abbrev mA (m : Mem) : Mem := VerifiedCC.Logic.setMem m S.b S.off S.bs
/-- The memory `O` and `R` are viewed in: before `I`'s store (`false`) or after it (`true`). -/
def bse (T : Target) (M : Mem) (d : Bool) : Mem := if d then S.mI T M else M

end IAH

/-! ### `I`'s node -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

theorem IAH.OK.lty (hS : S.OK L a M E) : S.lv.ty.quals.volatile = false ∧ S.kl ≠ .bool := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hS.lity
  rw [hS.lkind] at htk; cases htk
  exact ⟨htv, hkb⟩

theorem IAH.OK.lslotAt (hS : S.OK L a M E) (hI : HInv M E m) : SlotAt m S.bI S.offI S.nI S.alI := by
  obtain ⟨blk, hb, hok, hw⟩ := hS.lslot
  exact ⟨blk, by rw [hI.blocks]; exact hb, hok, hw⟩

theorem IAH.OK.lcellAt (hS : S.OK L a M E) (hI : HInv M E m) :
    cellValAt m S.bI S.offI S.nI S.sI S.alI = some S.x := by
  have := hS.lcell
  simpa only [cellValAt, hI.blocks] using this

theorem IAH.OK.lv_done (hS : S.OK L a M E) {kk kkv : RExpr} (hrel : RRel E kk kkv)
    (hk : PE ⟨L, a⟩ (hview M E) S.lv kkv) (hd : kk.done.isSome) :
    ∃ p pv fp, Reads fp ∧ kk = .loc p fp ∧ LeafRel E p pv ∧ litC (hview M E) pv = .blk S.bI S.offI .whole := by
  obtain ⟨pv, hpv, hlit⟩ := hS.lloc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc (hrel.done_of hd) (by simp [hpv])
  rw [hpv] at hq; cases hq
  cases hrel with
  | loc hl => exact ⟨_, _, fp, hf, rfl, hl, hlit⟩

theorem IAH.OK.lptrTo (hS : S.OK L a M E) (hI : HInv M E m) {kk kkv : RExpr} (hrl : RRel E kk kkv)
    (hpl : PE ⟨L, a⟩ (hview M E) S.lv kkv) :
    ∀ p f, kk = .loc p f → PtrTo m p S.bI S.offI ∧ PtrTo (m.commit p true) p S.bI S.offI := by
  intro p f e; subst e
  obtain ⟨p', pv, f', -, he, hl, hlit⟩ := hS.lv_done hrl hpl (by simp [RExpr.done])
  obtain ⟨hp, -⟩ := RExpr.loc.inj he
  subst hp
  exact ⟨(leafRel_ptrTo hS.cells hI hl hlit).1, leafRel_commit_ptrTo hS.cells hI hl hlit⟩

theorem IAH.OK.laliveB (hS : S.OK L a M E) (hI : HInv M E m) : m.aliveB S.bI = true := by
  obtain ⟨blk, hb, hok, -⟩ := hS.lslotAt hI
  simp [Mem.aliveB, hb, hok.2.1]

theorem reads_readTouch {t : Touch} (h : t.write = false) : Reads [t] := by
  intro t' ht; simp at ht; subst ht; exact h

/-- **The step of `I`'s node that makes a value**: the read through the
real location (committing it), the arithmetic, and the store. -/
theorem IAH.OK.inc_red_val (hS : S.OK L a M E) (hI : HInv M E m) {kk kkv : RExpr} (hrl : RRel E kk kkv)
    (hpl : PE ⟨L, a⟩ (hview M E) S.lv kkv) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kk]) m (.val v' fp') m') :
    v' = .int (S.vI L.target) ∧ ∃ p f₁, kk = .loc p f₁ ∧ MStep E m (m.commit p true) ∧
      m' = setMem (m.commit p true) S.bI S.offI (S.bsI L.target) ∧
      fp'.getLast? = some (cpdLTouch m S.lv S.bI S.offI S.nI S.sI) ∧ Reads fp'.dropLast := by
  obtain ⟨kc, sg, w, hct, hk, har⟩ := hS.arith
  obtain ⟨htv, -⟩ := hS.lty
  cases hred
  case incDec =>
    have hacc := ‹accessOf L.target (L.enums a.unit) S.lv.ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have htl := ‹intKindIn (L.enums a.unit) S.lv.ty.ty = _›
    have hctk := ‹S.ct.ty = _›
    have hk' := ‹arithIntOf S.k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    rw [hS.lacc] at hacc; cases hacc
    obtain ⟨p, pv, f₁, hf₁, hkl, hlr, hlit⟩ := hS.lv_done hrl hpl (by simp [RExpr.done])
    obtain ⟨rfl, rfl⟩ := RExpr.loc.inj hkl.symm
    obtain ⟨hP, hms⟩ := leafRel_ptrTo hS.cells hI hlr hlit
    obtain ⟨hb', ho', rfl, hx⟩ := hP.loadV_cellAt_inv (hS.lcellAt hI) hload
    obtain rfl := hb'.symm
    obtain rfl := ho'.symm
    cases hx
    rw [hS.lkind] at htl; cases htl
    rw [hct] at hctk; cases hctk
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    have hs₁ : SlotAt (m.commit p true) S.bI S.offI (Chunk.int S.nI S.sI).size S.alI := by
      obtain ⟨blk, hb, hok, hw⟩ := hS.lslotAt hI
      exact ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, hok, hw⟩
    have hP₁ := leafRel_commit_ptrTo hS.cells hI hlr hlit
    obtain ⟨-, -, rfl⟩ := store_ptrTo_inv hs₁ hP₁ (encode_int S.nI S.sI _) hst
    refine ⟨rfl, p, _, rfl, hms, ?_, by simp [cpdLTouch, Chunk.size], ?_⟩
    · rw [commit_commit_true]; rfl
    · simpa using reads_append hf₁ (reads_readTouch rfl)
  case fincDec =>
    have hk' := ‹(match S.k with | .float => _ | .double => _ | _ => none) = some _›
    revert hk hk'; cases S.k <;> simp [arithIntOf]
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hrl; done)
    | (cases hrl with | op hn _ => exact (not_hnode hn (fun _ _ _ hf => by cases hf)).elim)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact (hrl.not_pend rfl).elim)

/-- **The steps of `I`'s node**: the store, made (after the location's
commit, one of the run's memory steps) or deferred, its writes to `bI`. -/
theorem IAH.OK.inc_red_node (hS : S.OK L a M E) (hI : HInv M E m) {kk kkv : RExpr} (hrl : RRel E kk kkv)
    (hpl : PE ⟨L, a⟩ (hview M E) S.lv kkv) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kk]) m r' m') :
    (∃ fp m₁, WAt S.bI fp ∧ MStep E m m₁ ∧ r' = .val (.int (S.vI L.target)) fp ∧
        m' = setMem m₁ S.bI S.offI (S.bsI L.target)) ∨
      (∃ fp, WAt S.bI fp ∧ r' = .pend (S.iP L.target) (.val (.int (S.vI L.target)) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, p, f₁, -, hms, rfl, hlast, hr⟩ := hS.inc_red_val hI hrl hpl hred
    exact .inl ⟨fp', _, wat_of_last hlast rfl hr, hms, rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₂ v₀ fp₀ m₃ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, p', f₁, hkl, -, rfl, hl', hr⟩ := hS.inc_red_val hI hrl hpl hin
      obtain ⟨hp₁, -⟩ := RExpr.loc.inj hkl
      subst hp₁
      have hwat := wat_of_last hl' rfl hr
      rw [hl'] at hlast
      cases hlast
      rw [hcm] at hb₂ ⊢
      obtain ⟨he, hm⟩ := defer_eq_slot (hS.lslotAt hI) hb₁ hb₂
      exact .inr ⟨fp₀, hwat, by simp only [rmwNode]; rw [he], hm⟩
    | pendLift _ hk => exact absurd (getElem_singleton_pend hk) (fun he => by subst he; exact hrl.not_pend rfl)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hrl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- `I`'s node with its operand evaluated has a step, in any memory where
the object is a slot holding `x` that the real location points to, before
and after its commit. -/
theorem IAH.OK.inc_red_exists (hS : S.OK L a M E) {kk kkv : RExpr} (hrl : RRel E kk kkv)
    (hpl : PE ⟨L, a⟩ (hview M E) S.lv kkv) (hd : kk.done.isSome) {m₁ : Mem}
    (hs : SlotAt m₁ S.bI S.offI S.nI S.alI) (hc : cellValAt m₁ S.bI S.offI S.nI S.sI S.alI = some S.x)
    (hP : ∀ p f, kk = .loc p f → PtrTo m₁ p S.bI S.offI ∧ PtrTo (m₁.commit p true) p S.bI S.offI) :
    ∃ v fp m', Red ⟨L, a⟩ (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kk]) m₁ (.val v fp) m' := by
  obtain ⟨kc, sg, w, hct, hk, har⟩ := hS.arith
  obtain ⟨htv, -⟩ := hS.lty
  obtain ⟨p, pv, f₁, hf₁, rfl, -, -⟩ := hS.lv_done hrl hpl hd
  obtain ⟨hP₀, hP₁⟩ := hP p f₁ rfl
  have htl : intKindIn (L.enums a.unit) S.lv.ty.ty = some S.kl := by rw [hS.lkind]; rfl
  have hs₁ : SlotAt (m₁.commit p true) S.bI S.offI (Chunk.int S.nI S.sI).size S.alI := by
    obtain ⟨blk, hb, hok, hw⟩ := hs
    exact ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, hok, hw⟩
  exact ⟨_, _, _, .incDec htv hS.lacc htl hct hk (hP₀.loadV_cellAt hc) har
    (store_ptrTo hs₁ hP₁ (encode_int S.nI S.sI _)) (not_writeClash_reads hf₁ _)⟩

theorem bfAccessed_incDec_RRel {lhs : Ast.Expr} {pre inc : Bool} {k : ArithKind} {ct : QualType}
    {fe : Bool} {ty : QualType} {kk kkv : RExpr} {q} (hl : RRel E kk kkv)
    (h : bfAccessed (.op (.incDec pre inc lhs k ct fe) ty [kk]) = some q) : False := by
  unfold bfAccessed at h
  split at h <;> (rename_i heq; simp only [RExpr.op.injEq, reduceCtorEq, false_and, and_false,
    ExprNode.incDec.injEq, List.cons.injEq] at heq)
  · obtain ⟨-, -, rfl, -⟩ := heq
    cases hl with | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
  · cases h

/-- **`I`'s node is not undefined.** -/
theorem IAH.OK.inc_not_redUB (hS : S.OK L a M E) (hI : HInv M E m) {kk kkv : RExpr} (hrl : RRel E kk kkv)
    (hpl : PE ⟨L, a⟩ (hview M E) S.lv kkv) :
    ¬ RedUB ⟨L, a⟩ (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kk]) m := by
  have hcell := hS.lcellAt hI
  have hslot := hS.lslotAt hI
  have hal := hS.laliveB hI
  have hP := hS.lptrTo hI hrl hpl
  intro hu
  cases hu with
  | placed hrm hs hn =>
    have hsh := Shape.revealMore hrm
    obtain ⟨v, fp, m', hred⟩ := hS.inc_red_exists hrl hpl (hs.1 _ (by simp)) (slotAt_revealMore hrm hslot)
      (cellValAt_revealMore hrm hcell)
      (fun p f e => ⟨(hP p f e).1.shape hsh, (hP p f e).2.shape (hsh.commit p true)⟩)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    cases kk <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    rw [hS.lacc] at ha'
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
    cases kk <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hb', ho'⟩ := (hP _ _ rfl).1.resolve_inv hal hres
    obtain rfl := hb'.symm
    obtain rfl := ho'.symm
    exact not_volTouch (by simpa using namedObj_volFree hS.lvol) (hslot.nonvol hb₁) hvt
  | nullptrAccess hn => cases kk <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf; cases hrl with | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
  | volBitField hba => exact bfAccessed_incDec_RRel hrl hba
  | volAgg hacc _ _ htc =>
    cases kk <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [hS.lkind] at htc
  | volVa hva => cases kk <;> simp [vaAccessed] at hva

theorem IAH.OK.inc_inert_node (hS : S.OK L a M E) (hI : HInv M E m) {kk kkv : RExpr} (hrl : RRel E kk kkv)
    (hpl : PE ⟨L, a⟩ (hview M E) S.lv kkv) :
    Inert L a m (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kk]) := by
  obtain ⟨htv, -⟩ := hS.lty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by cases kk <;> simp [VolRedex]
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
    notVolRMWRedex := by cases kk <;> simp [VolRMWRedex, htv]
    notUB := hS.inc_not_redUB hI hrl hpl
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := hS.inc_red_exists hrl hpl (hs.1 _ (by simp)) (hS.lslotAt hI) (hS.lcellAt hI)
        (hS.lptrTo hI hrl hpl)
      exact ⟨_, _, hred⟩ }

end

/-! ### The memories `O` and `R` are viewed in -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

theorem addPtr_hview_setMem {M : Mem} {E : List HCell} {bI : BlockId} {offI : Nat} {bs : List AByte} {q : Ptr}
    {k : Int} {b : BlockId} {off : Nat} {s : PtrSub} (h : addPtr (hview M E) q k = some (.blk b off s)) (hne : b ≠ bI) :
    addPtr (hview (VerifiedCC.Logic.setMem M bI offI bs) E) q k = some (.blk b off s) := by
  obtain ⟨b', off', s', blk, hlit, -, -, -, -, -, -, he⟩ := addPtr_some h
  cases he
  have hl : litC (hview (VerifiedCC.Logic.setMem M bI offI bs) E) q = litC (hview M E) q := by
    cases q <;> simp [litC, hview_choiceOf]
  rw [addPtr_litC, hlit] at h
  rw [addPtr_litC, hl, hlit]
  simpa [addPtr, hview_blocks, setMem_blocks_ne hne] using h

theorem IAH.OK.cellsB (hS : S.OK L a M E) (d : Bool) : HCells (S.bse L.target M d) E := by
  cases d
  · exact hS.cells
  · exact hS.cells.setMem hS.lne

theorem IAH.OK.agOB (hS : S.OK L a M E) (d : Bool) :
    ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ (hview (S.bse L.target M d) E) (hview M E) e₀ := by
  cases d
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agO

theorem IAH.OK.agRB (hS : S.OK L a M E) (d : Bool) :
    ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (hview (S.bse L.target M d) E) (hview M E) e₀ := by
  cases d
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agR

theorem IAH.OK.avOB (hS : S.OK L a M E) (d : Bool) : LoadsAvoid ⟨L, a⟩ (hview (S.bse L.target M d) E) S.bI S.O :=
  hS.avO.agree (hS.agOB d)

theorem IAH.OK.avRB (hS : S.OK L a M E) (d : Bool) : LoadsAvoid ⟨L, a⟩ (hview (S.bse L.target M d) E) S.bI S.R :=
  hS.avR.agree (hS.agRB d)

theorem IAH.OK.optrB (hS : S.OK L a M E) (d : Bool) : ptrVal ⟨L, a⟩ (hview (S.bse L.target M d) E) S.O = some S.pO := by
  rw [(hS.agOB d _ .refl).2.1]; exact hS.optr

theorem IAH.OK.rvalB (hS : S.OK L a M E) (d : Bool) : pureVal ⟨L, a⟩ (hview (S.bse L.target M d) E) S.R = some S.v := by
  rw [(hS.agRB d _ .refl).1]; exact hS.rval

theorem IAH.OK.addB (hS : S.OK L a M E) (d : Bool) :
    addPtr (hview (S.bse L.target M d) E) S.pO (S.kI L.target) = some (.blk S.b S.off .whole) := by
  cases d
  · exact hS.add
  · exact addPtr_hview_setMem hS.add hS.ne

theorem IAH.OK.slotB (hS : S.OK L a M E) (d : Bool) : SlotAt (S.bse L.target M d) S.b S.off S.n S.al := by
  cases d
  · exact hS.slot
  · exact slotAt_setMem hS.slot

theorem IAH.OK.slotR (hS : S.OK L a M E) {d : Bool} (hI : HInv (S.bse L.target M d) E m) :
    SlotAt m S.b S.off S.n S.al := by
  obtain ⟨blk, hb, hok, hw⟩ := hS.slotB d
  exact ⟨blk, by rw [hI.blocks]; exact hb, hok, hw⟩

/-- A real location related to the object's block pointer points to it, and committing it is a memory step. -/
theorem IAH.OK.ptrToB (hS : S.OK L a M E) {d : Bool} (hI : HInv (S.bse L.target M d) E m) {p : Ptr}
    (hl : LeafRel E p (.blk S.b S.off .whole)) : PtrTo m p S.b S.off ∧ MStep E m (m.commit p true) :=
  leafRel_ptrTo (hS.cellsB d) hI hl rfl

theorem IAH.OK.tL (hS : S.OK L a M E) : S.tL.quals.volatile = false ∧ ∃ k, S.tL.ty = .int k ∧ k ≠ .bool := by
  obtain ⟨k, hk, hkb, htv⟩ := intTy_ty hS.ity
  exact ⟨htv, k, hk, hkb⟩

end

/-! ### `O ± I`'s node -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

/-- **The pointer addition's step**, its operands evaluated: a pointer
related to the object's, and a memory step. -/
theorem IAH.OK.red_ptrAddH (hS : S.OK L a M E) {d : Bool} (hI : HInv (S.bse L.target M d) E m) {kO kOv : RExpr}
    (hrO : RRel E kO kOv) (hO : PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.O kOv) {fp : Footprint}
    (hf : WAt S.bI fp) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, .val (.int (S.vI L.target)) fp]) m r' m') :
    MStep E m m' ∧ ∃ p fp', r' = .val (.ptr p) fp' ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp' := by
  have hadd := hS.addB d
  have hE := hS.cellsB d
  obtain ⟨b', off', ps, blk, hlit, -, -, -, -, -, -, he⟩ := addPtr_some hadd
  cases hred
  case ptrAdd =>
    rename_i hpa
    cases hrO with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl =>
    obtain ⟨hq', hf₁⟩ := hO.ptr_inv
    rw [hS.optrB d] at hq'; cases hq'
    rcases litC_eq_blk hlit with hq | ⟨b₁, j, hq, rfl, hcj⟩
    · rw [hq] at hl hadd
      obtain ⟨hl', hms⟩ := leaf_ptrAdd hI hE hl hadd hpa
      exact ⟨hms, _, _, rfl, hl', wat_append (wat_reads hf₁) hf⟩
    · rw [hq] at hl
      rcases hl with rfl | ⟨c, -, -, hc⟩
      · have hcm : m.choiceOf j = some true := hI.frame.choice_some (by rwa [hview_choiceOf] at hcj)
        have hlm : litC m (.amb b₁ b' j ps) = .blk b' 0 ps := by simp [litC, hcm]
        rw [norm_of_litC hlm] at hpa
        obtain rfl := ptrAdd_blk_inv hpa
        exact ⟨.inl (commitAdd_of_litC hlm _), _, _, rfl, .inl he.symm, wat_append (wat_reads hf₁) hf⟩
      · simp [HCell.lit] at hc
  case pendLift i _ _ _ hk =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact (hrO.not_pend rfl).elim
    | 1, hk => simp at hk
  all_goals simp_all [storeLhs, compoundLhs, vmStride]

/-- **The pointer addition is inert** when its evaluated `I` operand, once
a value, is `I`'s value. -/
theorem IAH.OK.inert_ptrAddH (hS : S.OK L a M E) {d : Bool} (hI : HInv (S.bse L.target M d) E m)
    {kO kOv kI : RExpr} (hrO : RRel E kO kOv) (hO : PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.O kOv)
    (htO : TAvoid S.bI kOv) (hkI : kI.done.isSome → ∃ fp, kI = .val (.int (S.vI L.target)) fp ∧ WAt S.bI fp) :
    Inert L a m (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) := by
  have hE := hS.cellsB d
  have hex : ∀ m₁, HFwd (S.bse L.target M d) E m₁ → (∀ k ∈ [kO, kI], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) m₁ r' m' := by
    intro m₁ hF hd
    obtain ⟨q, f₁, hq, hf₁, he⟩ := hO.done_ptr (hrO.done_of (hd kO (by simp))) (by simp [hS.optrB d])
    subst he
    rw [hS.optrB d] at hq; cases hq
    obtain ⟨f₂, rfl, hf₂⟩ := hkI (hd kI (by simp))
    cases hrO with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl =>
    have hc := not_conflict_avoid hf₁ (fun t ht => htO t (by simpa [RExpr.touched] using ht)) hf₂
    obtain ⟨p', hpa⟩ := hF.leaf_ptrAdd hl (hS.addB d)
    exact ⟨_, _, .ptrAdd (noConflict_pair hc.1 hc.2) hpa⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ ((hI.hfwd hE).revealMore hrm) hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ (hI.hfwd hE) hs.1 }

end

/-! ### `*(O ± I)`'s node -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

/-- **The indirection is inert** when its operand, once a value, is a pointer. -/
theorem inert_derefH {k : RExpr} (hk : k.done.isSome → ∃ p fp, k = .val (.ptr p) fp) :
    Inert L a m (.op (.deref S.P S.sb) S.tL [k]) := by
  have hex : ∀ M₁, (∀ k' ∈ [k], k'.done.isSome) → ∃ r' m', Red ⟨L, a⟩ (.op (.deref S.P S.sb) S.tL [k]) M₁ r' m' := by
    intro M₁ hd
    obtain ⟨p, fp, rfl⟩ := hk (hd k (by simp))
    exact ⟨_, _, .deref⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => hex _ hs.1 }

/-- The indirection's step, its operand a value: the location. -/
theorem red_derefH {m' : Mem} {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e)
    (hq : k.done.isSome → ∃ p fp, k = .val (.ptr p) fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp)
    (hred : Red ⟨L, a⟩ (.op (.deref S.P S.sb) S.tL [k]) m r' m') :
    m' = m ∧ ∃ p fp, k = .val (.ptr p) fp ∧ r' = .loc p fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp := by
  cases hred
  case deref => obtain ⟨_, _, he, hl, hf⟩ := hq rfl; cases he; exact ⟨rfl, _, _, rfl, rfl, hl, hf⟩
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; exact (hk _ _ hk').elim
  all_goals simp_all [storeLhs]

end

/-! ### The assignment's node -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

/-- The assignment's step that makes a value: the store through the real location. -/
theorem IAH.OK.asg_red_val (hS : S.OK L a M E) {R' : Ast.Expr} {p : Ptr} {f₁ f₂ : Footprint}
    (hs : SlotAt m S.b S.off S.n S.al) (hP : PtrTo m p S.b S.off) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R') S.ty [.loc p f₁, .val (.int S.v) f₂]) m (.val v' fp') m') :
    v' = .int S.v ∧ m' = setMem (m.commit p true) S.b S.off S.bs ∧
      fp'.getLast? = some (asgLTouch m S.Lx S.b S.off (.int S.n S.sg)) := by
  obtain ⟨htv, k, hk, -⟩ := hS.tL
  have ha := hS.acc
  cases hred
  all_goals first | (simp_all [Ast.Expr.ty]; done) | skip
  have hacc := ‹accessOf L.target (L.enums a.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty] at hacc
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨rfl, rfl, rfl⟩ := store_ptrTo_inv hs hP (encode_int S.n S.sg S.v) hst
  exact ⟨rfl, rfl, by simp [asgLTouch]⟩

/-- **The assignment's steps**, its operands evaluated: the store, made
(its location committed) or deferred. -/
theorem IAH.OK.asg_red (hS : S.OK L a M E) {R' : Ast.Expr} {p : Ptr} {f₁ f₂ : Footprint}
    (hs : SlotAt m S.b S.off S.n S.al) (hP : PtrTo m p S.b S.off) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R') S.ty [.loc p f₁, .val (.int S.v) f₂]) m r' m') :
    (∃ fp, r' = .val (.int S.v) fp ∧ m' = setMem (m.commit p true) S.b S.off S.bs) ∨
      (∃ fp, r' = .pend S.aP (.val (.int S.v) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := hS.asg_red_val hs hP hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p' f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl' hnc hin hlast hww hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := hS.asg_red_val hs hP hin
      rw [hcm] at hb₂ ⊢
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := hs
      have hlen : S.bs.length = (Chunk.int S.n S.sg).size :=
        encode_length (encode_int S.n S.sg S.v) (.inl ⟨_, _, _, rfl, rfl⟩)
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk S.off S.bs
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
    | pendLift _ hk =>
      rename_i i _ _
      match i, hk with
      | 0, hk => simp at hk
      | 1, hk => simp at hk
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> simp_all [compoundLhs, vmStride]
  | .op _ _ _, hred => cases hred <;> simp_all [compoundLhs]
  | .seqd _ _ _ _, hred => cases hred
  | .hole _, hred => cases hred

/-- **The assignment is inert** in a memory where its object is a slot,
when its operands, once evaluated, are a location pointing to it and
`R`'s value; the left one's writes are to `I`'s block only, and the
right one's footprint only reads (`hR`) and touches no byte of `I`'s
block (`htR`). -/
theorem IAH.OK.inert_asgH (hS : S.OK L a M E) {R' : Ast.Expr} {kL kR : RExpr} (hs : SlotAt m S.b S.off S.n S.al)
    (hL : kL.done.isSome → ∃ p fp, kL = .loc p fp ∧ PtrTo m p S.b S.off ∧ WAt S.bI fp)
    (hLb : ∀ x c i t ks, kL ≠ .op (.bitField x c i) t ks)
    (hR : kR.done.isSome → ∃ fp, Reads fp ∧ kR = .val (.int S.v) fp) (htR : ∀ t ∈ kR.touched, t.blk ≠ S.bI) :
    Inert L a m (.op (.assign S.Lx R') S.ty [kL, kR]) := by
  obtain ⟨htv, k, hk, -⟩ := hS.tL
  have hal : m.aliveB S.b = true := by
    obtain ⟨blk, hb, hok, -⟩ := hs; simp [Mem.aliveB, hb, hok.2.1]
  have hex : ∀ M₁, SlotAt M₁ S.b S.off S.n S.al → (∀ p f, kL = .loc p f → PtrTo M₁ p S.b S.off) →
      (∀ k ∈ [kL, kR], k.done.isSome) → ∃ r' m', Red ⟨L, a⟩ (.op (.assign S.Lx R') S.ty [kL, kR]) M₁ r' m' := by
    intro M₁ hs₁ hP₁ hd
    obtain ⟨p, f₁, rfl, -, hf₁⟩ := hL (hd kL (by simp))
    obtain ⟨f₂, hf₂, rfl⟩ := hR (hd kR (by simp))
    have hc := not_conflict_avoid hf₂ (fun t ht => htR t (by simpa [RExpr.touched] using ht)) hf₁
    refine ⟨_, _, .assign htv hS.acc (noConflict_pair hc.2 hc.1) (store_ptrTo hs₁ (hP₁ _ _ rfl) (encode_int _ _ _)) ?_⟩
    exact not_writeClash_wat (wat_append hf₁ (wat_reads hf₂)) hS.ne
  have hP : ∀ p f, kL = .loc p f → PtrTo m p S.b S.off := by
    rintro p f rfl
    obtain ⟨_, _, he, hP, -⟩ := hL (by simp [RExpr.done])
    cases he; exact hP
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv, Ast.Expr.ty] at hvol
    notVolRedex := by cases kL <;> cases kR <;> simp [VolRedex, htv, Ast.Expr.ty]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, Ast.Expr.ty, hk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hsl hn =>
        exact hn (hex _ (slotAt_revealMore hrm hs) (fun p f e => (hP p f e).shape (Shape.revealMore hrm)) hsl.1)
      | picked _ hrc =>
        obtain ⟨_, _, _, _, hrt, -⟩ := hrc
        simp [readTarget] at hrt
      | volObj hacc htv' hen hva hres hb₁ hvt hs' =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨rfl, rfl⟩ := (hP _ _ rfl).resolve_inv hal hres
        exact not_volTouch (by simpa using namedObj_volFree hS.vol) (hs.nonvol hb₁) hvt
      | volCplxStore hvol => simp [htv, Ast.Expr.ty] at hvol
      | nullptrAccess hn =>
        cases kL <;> cases kR <;> simp only [NullptrRedex] at hn <;> simp_all [IAH.Lx, Ast.Expr.ty]
      | bitField _ hbf => cases hbf; exact hLb _ _ _ _ _ rfl
      | volBitField hba =>
        obtain ⟨x, c, i, t, ks, rfl⟩ := bfAccessed_assign hba
        exact hLb _ _ _ _ _ rfl
      | volAgg hacc _ _ htc =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        simp_all [IAH.Lx, Ast.Expr.ty]
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hsl => hex _ hs hP hsl.1 }

end

/-! ### The forms -/

@[simp] theorem IAH.bse_false (S : IAH) (T : Target) (M : Mem) : S.bse T M false = M := rfl
@[simp] theorem IAH.bse_true (S : IAH) (T : Target) (M : Mem) : S.bse T M true = S.mI T M := rfl

section
variable (L : Linked) (a : Act) (M : Mem) (E : List HCell) (S : IAH)

/-- The forms of `I`, before its store (the memory has `HInv` relative to `M`). -/
inductive IFH : RExpr → Prop
  | src : IFH (.src S.I)
  | node {kl klv} : RRel E kl klv → PE ⟨L, a⟩ (hview M E) S.lv klv →
      IFH (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kl])
  | pend {fp} : WAt S.bI fp → IFH (.pend (S.iP L.target) (.val (.int (S.vI L.target)) fp))

/-- The forms of `O ± I` with `I`'s value known, `O` viewed before `I`'s
store (`d = false`) or after it (`d = true`). -/
inductive PVH (d : Bool) : RExpr → Prop
  | node {kO kOv fp} : RRel E kO kOv → PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.O kOv → TAvoid S.bI kOv →
      WAt S.bI fp → PVH d (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, .val (.int (S.vI L.target)) fp])
  | val {p fp} : LeafRel E p (.blk S.b S.off .whole) → WAt S.bI fp → PVH d (.val (.ptr p) fp)

/-- The forms of `O ± I`, `d` whether `I`'s store is made. -/
inductive PFH : Bool → RExpr → Prop
  | src : PFH false (.src S.P)
  | node {kO kOv kI} : RRel E kO kOv → PE ⟨L, a⟩ (hview M E) S.O kOv → TAvoid S.bI kOv → IFH L a M E S kI →
      PFH false (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI])
  | vd {k} : PVH L a M E S true k → PFH true k
  | vp {k} : PVH L a M E S false k → PFH false (.pend (S.iP L.target) k)

/-- The forms of `*(O ± I)` with `I`'s value known. -/
inductive LVH (d : Bool) : RExpr → Prop
  | node {k} : PVH L a M E S d k → LVH d (.op (.deref S.P S.sb) S.tL [k])
  | loc {p fp} : LeafRel E p (.blk S.b S.off .whole) → WAt S.bI fp → LVH d (.loc p fp)

/-- The forms of `*(O ± I)`. -/
inductive DFH : Bool → RExpr → Prop
  | src : DFH false (.src S.Lx)
  | node {d k} : PFH L a M E S d k → DFH d (.op (.deref S.P S.sb) S.tL [k])
  | vd {k} : LVH L a M E S true k → DFH true k
  | vp {k} : LVH L a M E S false k → DFH false (.pend (S.iP L.target) k)

/-- **The forms of `*(O ± I) = R`**, in real memories of the run, each
with `HInv` relative to `M` with whichever stores have fired applied:
none (`src`, `node` with `d = false`, `vp`, `pIA`), `I`'s (`node` with
`d = true`, `pA`), the assignment's (`pI`), or both (`done`). -/
inductive AFH : RExpr → Mem → Prop
  | src : AFH (.src S.A) M
  | node {d kL kR kRv m} : HInv (S.bse L.target M d) E m → DFH L a M E S d kL → RRel E kR kRv →
      PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.R kRv → TAvoid S.bI kRv →
      AFH (.op (.assign S.Lx S.R) S.ty [kL, kR]) m
  | vp {kL kR kRv m} : HInv M E m → LVH L a M E S false kL → RRel E kR kRv → PE ⟨L, a⟩ (hview M E) S.R kRv →
      TAvoid S.bI kRv → AFH (.pend (S.iP L.target) (.op (.assign S.Lx S.R) S.ty [kL, kR])) m
  | done {fp m} : HInv (S.mIA L.target M) E m → AFH (.val (.int S.v) fp) m
  | pA {fp m} : HInv (S.mI L.target M) E m → AFH (.pend S.aP (.val (.int S.v) fp)) m
  | pI {fp m} : HInv (S.mA M) E m → AFH (.pend (S.iP L.target) (.val (.int S.v) fp)) m
  | pIA {fp m} : HInv M E m → AFH (.pend (S.iP L.target) (.pend S.aP (.val (.int S.v) fp))) m

end

/-! ### `I`'s forms -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

theorem not_exprConflict_singleH {nd : ExprNode} {ty : QualType} {e : Ast.Expr} {B : Mem} {kk kkv : RExpr}
    (hrl : RRel E kk kkv) (hpl : PE ⟨L, a⟩ (hview B E) e kkv) : ¬ ExprConflict (.op nd ty [kk]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_single hp with ⟨he, -⟩ | ⟨kk', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
    match i, j, hi, hj with
    | 0, 0, _, _ => exact hij rfl
  · exact hrl.not_exprConflict hpl ⟨n', ty', kids, _, _, hp', hc⟩

theorem IFH.not_done {k : RExpr} (h : IFH L a M E S k) : k.done = none := by cases h <;> rfl

theorem IFH.wat {k : RExpr} (h : IFH L a M E S k) : WAt S.bI k.touched := by
  cases h with
  | src => exact wat_nil
  | node hrl hpl => simpa [RExpr.touched, touchedList] using wat_reads (bx := S.bI) (hrl.reads hpl)
  | pend hf => simpa [RExpr.touched] using hf

theorem IFH.nc {k : RExpr} (h : IFH L a M E S k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hrl hpl => exact not_exprConflict_singleH hrl hpl
  | pend => exact not_exprConflict_pend

theorem IFH.not_pendLift {k : RExpr} (h : IFH L a M E S k) {st : PendStore} {e : RExpr} (he : k = .pend st e) :
    st = S.iP L.target ∧ ∃ fp, e = .val (.int (S.vI L.target)) fp ∧ WAt S.bI fp := by
  cases h <;> cases he; exact ⟨rfl, _, rfl, ‹_›⟩

variable (hS : S.OK L a M E)
include hS

theorem IFH.inert {k r₀ x k' : RExpr} (hI : HInv M E m) (h : IFH L a M E S k) (hp : Plug k r₀ x k') :
    Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hrl hpl =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact hS.inc_inert_node hI hrl hpl
    · exact hrl.inert_at hS.cells hI hpl hp'
  | pend =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem IFH.inertRet {k r₀ x k' : RExpr} (hI : HInv M E m) (h : IFH L a M E S k) (hp : PlugRet k r₀ x k') :
    Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hrl hpl =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact hS.inc_inert_node hI hrl hpl
    · exact hrl.inert_ret hS.cells hI hpl hp'
  | pend =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

/-- **The steps of `I`**: to another of its forms, with less work left,
or to its value, the store made into a memory of the run. -/
theorem IFH.step {k r₀ x k' : RExpr} {m' : Mem} (hI : HInv M E m) (h : IFH L a M E S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') :
    (HInv M E m' ∧ IFH L a M E S k' ∧ incW S.lv k' < incW S.lv k) ∨
      (∃ fp m₁, k' = .val (.int (S.vI L.target)) fp ∧ WAt S.bI fp ∧ HInv M E m₁ ∧
        m' = setMem m₁ S.bI S.offI (S.bsI L.target)) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      obtain ⟨pv, hpv, -⟩ := hS.lloc
      exact .inl ⟨hI, .node (.src hS.lfrag) (.src (good_of_locVal hpv)), by simp [incW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kk kkv hrl hpl =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
    · rcases hS.inc_red_node hI hrl hpl hred with ⟨fp, m₁, hf, hms, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact .inr ⟨fp, m₁, rfl, hf, hms.hInv hI, rfl⟩
      · exact .inl ⟨hI, .pend hf, by simp [incW]⟩
    · obtain ⟨kkv', hpl', hrl', hlt, hI'⟩ := hrl.step hS.cells hI hpl hp'' hred
      have h₁ := hrl.W_eq
      have h₂ := hrl'.W_eq
      exact .inl ⟨hI', .node hrl' hpl', by simp [incW, Wl]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd (hS.lslotAt hI) hred
      exact .inr ⟨fp, m, rfl, hf, hI, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

/-- `I` has a step. -/
theorem IFH.exists {k : RExpr} (hI : HInv M E m) (h : IFH L a M E S k) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok, -⟩ := hS.lslotAt hI
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk kkv hrl hpl =>
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hb', hred⟩ := hrl.exists_red hS.cells hI hpl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb'⟩
    | some _ =>
      obtain ⟨v, fp, m'', hred⟩ := hS.inc_red_exists hrl hpl (by simp [hdl]) (hS.lslotAt hI) (hS.lcellAt hI)
        (hS.lptrTo hI hrl hpl)
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩

end

/-! ### `O ± I`'s forms -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

theorem PVH.wat {d : Bool} {k : RExpr} (h : PVH L a M E S d k) : WAt S.bI k.touched := by
  cases h with
  | node hrO hO _ hf =>
    simpa [RExpr.touched, touchedList] using wat_append (wat_reads (bx := S.bI) (hrO.reads hO)) hf
  | val _ hf => simpa [RExpr.touched] using hf

theorem PVH.nc {d : Bool} {k : RExpr} (h : PVH L a M E S d k) : ¬ ExprConflict k := by
  cases h with
  | node hrO hO ht hf =>
    have hc := hrO.not_conflictT hO ht (show WAt S.bI (RExpr.val (.int (S.vI L.target)) _).touched from hf)
    exact not_exprConflict_two (hrO.not_exprConflict hO) VerifiedCC.Logic.not_exprConflict_val
      (not_kidsConflict_pair hc.1 hc.2)
  | val => exact VerifiedCC.Logic.not_exprConflict_val

theorem PVH.not_pend {d : Bool} {k : RExpr} (h : PVH L a M E S d k) {st : PendStore} {e : RExpr} :
    k ≠ .pend st e := by
  cases h <;> simp

theorem PVH.done {d : Bool} {k : RExpr} (h : PVH L a M E S d k) (hd : k.done.isSome) :
    ∃ p fp, k = .val (.ptr p) fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp := by
  cases h with
  | node => simp [RExpr.done] at hd
  | val hl hf => exact ⟨_, _, rfl, hl, hf⟩

theorem PFH.wat {d : Bool} {k : RExpr} (h : PFH L a M E S d k) : WAt S.bI k.touched := by
  cases h with
  | src => exact wat_nil
  | node hrO hO _ hI =>
    simpa [RExpr.touched, touchedList] using wat_append (wat_reads (bx := S.bI) (hrO.reads hO)) hI.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

theorem PFH.nc {d : Bool} {k : RExpr} (h : PFH L a M E S d k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hrO hO ht hI =>
    have hc := hrO.not_conflictT hO ht hI.wat
    exact not_exprConflict_two (hrO.not_exprConflict hO) hI.nc (not_kidsConflict_pair hc.1 hc.2)
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem PFH.done {d : Bool} {k : RExpr} (h : PFH L a M E S d k) (hd : k.done.isSome) :
    d = true ∧ ∃ p fp, k = .val (.ptr p) fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => exact ⟨rfl, hv.done hd⟩
  | vp => simp [RExpr.done] at hd

variable (hS : S.OK L a M E)
include hS

theorem PVH.inert {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : PVH L a M E S d k)
    (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | node hrO hO ht hf =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAddH hI hrO hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hrO.inert_at (hS.cellsB d) hI hO hp'
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem PVH.inertRet {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : PVH L a M E S d k)
    (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | node hrO hO ht hf =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAddH hI hrO hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hrO.inert_ret (hS.cellsB d) hI hO hp'
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The steps of `O ± I` with `I`'s value known**: memory steps of the run. -/
theorem PVH.step {d : Bool} {k r₀ x k' : RExpr} {m' : Mem} (hI : HInv (S.bse L.target M d) E m)
    (h : PVH L a M E S d k) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ m x m') :
    HInv (S.bse L.target M d) E m' ∧ PVH L a M E S d k' ∧ pW S.O S.lv k' < pW S.O S.lv k := by
  cases h with
  | node hrO hO ht hf =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨hms, p, fp', rfl, hl, hf'⟩ := hS.red_ptrAddH hI hrO hO hf hred
      exact ⟨hms.hInv hI, .val hl hf', by simp [pW]⟩
    · obtain ⟨kOv', hO', hrO', hlt, hI', ht'⟩ := hrO.stepT (hS.cellsB d) hI hO (hS.avOB d) ht hp' hred
      have h₁ := hrO.W_eq
      have h₂ := hrO'.W_eq
      exact ⟨hI', .node hrO' hO' ht' hf, by simp [pW, incW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem PVH.exists {d : Bool} {k : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : PVH L a M E S d k)
    (hd : k.done = none) : ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node kO kOv fp hrO hO ht hf =>
    cases hdO : kO.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrO.exists_red (hS.cellsB d) hI hO hdO
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨r', m', hred⟩ := (hS.inert_ptrAddH hI hrO hO ht (fun _ => ⟨_, rfl, hf⟩)).slice
        ⟨by intro k hk; simp at hk; rcases hk with rfl | rfl; · rw [hdO]; rfl
            · rfl, by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | val => simp [RExpr.done] at hd

/-- `O`'s tree, rebased to the view after `I`'s store. -/
theorem PVH.up {k : RExpr} (h : PVH L a M E S false k) : PVH L a M E S true k := by
  cases h with
  | node hrO hO ht hf => exact .node hrO (hO.agree hS.agO) ht hf
  | val hl hf => exact .val hl hf

theorem PFH.inert {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : PFH L a M E S d k)
    (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hrO hO ht hIF =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAddH (d := false) hI hrO hO ht (fun hd => by rw [hIF.not_done] at hd; cases hd)
    · exact hrO.inert_at hS.cells hI hO hp'
    · exact hIF.inert hS hI hp'
  | vd hv => exact hv.inert hS hI hp
  | vp hv =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' => exact hv.inert hS hI hp'

theorem PFH.inertRet {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : PFH L a M E S d k)
    (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hrO hO ht hIF =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAddH (d := false) hI hrO hO ht (fun hd => by rw [hIF.not_done] at hd; cases hd)
    · exact hrO.inert_ret hS.cells hI hO hp'
    · exact hIF.inertRet hS hI hp'
  | vd hv => exact hv.inertRet hS hI hp
  | vp hv =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' => exact hv.inertRet hS hI hp'

/-- **The steps of `O ± I`**: `d` only moves from before `I`'s store to after it. -/
theorem PFH.step {d : Bool} {k r₀ x k' : RExpr} {m' : Mem} (hI : HInv (S.bse L.target M d) E m)
    (h : PFH L a M E S d k) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ m x m') :
    ∃ d', (d = true → d' = true) ∧ HInv (S.bse L.target M d') E m' ∧ PFH L a M E S d' k' ∧
      pW S.O S.lv k' < pW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨false, by simp, hI, .node (.src hS.ofrag) (.src (good_of_ptrVal hS.optr)) TAvoid.src .src,
        by simp [pW, W, incW] <;> omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kO kOv kI hrO hO ht hIF =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨kI', hp', rfl⟩
    · cases hred
      case pendLift i _ _ _ hk =>
        match i, hk with
        | 0, hk => simp at hk; subst hk; exact (hrO.not_pend rfl).elim
        | 1, hk =>
          simp at hk; subst hk
          obtain ⟨rfl, fp, rfl, hf⟩ := hIF.not_pendLift rfl
          exact ⟨false, by simp, hI, by simpa using PFH.vp (.node hrO hO ht hf), by simp [pW, incW]⟩
      all_goals first
        | (simp_all [storeLhs, compoundLhs, vmStride]; done)
        | (cases hIF; done)
        | skip
    · obtain ⟨kOv', hO', hrO', hlt, hI', ht'⟩ := hrO.stepT hS.cells hI hO hS.avO ht hp' hred
      have h₁ := hrO.W_eq
      have h₂ := hrO'.W_eq
      exact ⟨false, by simp, hI', .node hrO' hO' ht' hIF, by simp [pW]; omega⟩
    · rcases hIF.step hS hI hp' hred with ⟨hI', hIF', hw⟩ | ⟨fp, m₁, rfl, hf, hI₁, rfl⟩
      · exact ⟨false, by simp, hI', .node hrO hO ht hIF', by simp [pW]; omega⟩
      · refine ⟨true, by simp, hI₁.setMem, .vd (.node hrO (hO.agree hS.agO) ht hf), ?_⟩
        have h₁ := hrO.W_eq
        cases hIF <;> simp [pW, incW]
  | vd hv =>
    obtain ⟨hI', hv', hw⟩ := hv.step hS hI hp hred
    exact ⟨true, by simp, hI', .vd hv', hw⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd (hS.lslotAt hI) hred
      exact ⟨true, by simp, HInv.setMem hI, .vd (hv.up hS), by simp [pW]⟩
    | pend hp' =>
      obtain ⟨hI', hv', hw⟩ := hv.step hS hI hp' hred
      exact ⟨false, by simp, hI', .vp hv', by simp [pW]; omega⟩

theorem PFH.exists {d : Bool} {k : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : PFH L a M E S d k)
    (hd : k.done = none) : ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kO kOv kI hrO hO ht hIF =>
    cases hdO : kO.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrO.exists_red hS.cells hI hO hdO
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨r₀, x', k', m', hp, hred, hb⟩ := hIF.exists hS hI
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
  | vd hv => exact hv.exists hS hI hd
  | vp hv =>
    obtain ⟨blk, hb, hok, -⟩ := hS.lslotAt hI
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩

end

/-! ### `*(O ± I)`'s forms -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

theorem LVH.wat {d : Bool} {k : RExpr} (h : LVH L a M E S d k) : WAt S.bI k.touched := by
  cases h with
  | node hv => simpa [RExpr.touched, touchedList] using hv.wat
  | loc _ hf => simpa [RExpr.touched] using hf

theorem LVH.nc {d : Bool} {k : RExpr} (h : LVH L a M E S d k) : ¬ ExprConflict k := by
  cases h with
  | node hv => exact not_exprConflict_one hv.nc
  | loc => exact not_exprConflict_loc

theorem LVH.not_pend {d : Bool} {k : RExpr} (h : LVH L a M E S d k) {st : PendStore} {e : RExpr} :
    k ≠ .pend st e := by
  cases h <;> simp

theorem LVH.done {d : Bool} {k : RExpr} (h : LVH L a M E S d k) (hd : k.done.isSome) :
    ∃ p fp, k = .loc p fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp := by
  cases h with
  | node => simp [RExpr.done] at hd
  | loc hl hf => exact ⟨_, _, rfl, hl, hf⟩

theorem LVH.not_bitField {d : Bool} {k : RExpr} (h : LVH L a M E S d k) :
    ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he; cases h <;> cases he

theorem DFH.wat {d : Bool} {k : RExpr} (h : DFH L a M E S d k) : WAt S.bI k.touched := by
  cases h with
  | src => exact wat_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

theorem DFH.nc {d : Bool} {k : RExpr} (h : DFH L a M E S d k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.nc
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem DFH.done {d : Bool} {k : RExpr} (h : DFH L a M E S d k) (hd : k.done.isSome) :
    d = true ∧ ∃ p fp, k = .loc p fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => exact ⟨rfl, hv.done hd⟩
  | vp => simp [RExpr.done] at hd

theorem DFH.not_bitField {d : Bool} {k : RExpr} (h : DFH L a M E S d k) :
    ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he
  cases h with
  | src => cases he
  | node => cases he
  | vd hv => exact hv.not_bitField _ _ _ _ _ he
  | vp => cases he

variable (hS : S.OK L a M E)
include hS

theorem LVH.inert {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : LVH L a M E S d k)
    (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefH fun hd => by obtain ⟨p, fp, h, -⟩ := hv.done hd; exact ⟨p, fp, h⟩
    · exact hv.inert hS hI hp'
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; exact inert_loc

theorem LVH.inertRet {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : LVH L a M E S d k)
    (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefH fun hd => by obtain ⟨p, fp, h, -⟩ := hv.done hd; exact ⟨p, fp, h⟩
    · exact hv.inertRet hS hI hp'
  | loc => obtain ⟨rfl, -⟩ := plugRet_loc hp; exact inert_loc

theorem LVH.step {d : Bool} {k r₀ x k' : RExpr} {m' : Mem} (hI : HInv (S.bse L.target M d) E m)
    (h : LVH L a M E S d k) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ m x m') :
    HInv (S.bse L.target M d) E m' ∧ LVH L a M E S d k' ∧ dW S.O S.lv k' < dW S.O S.lv k := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp', rfl⟩
    · obtain ⟨rfl, p, fp, -, rfl, hl, hf⟩ := red_derefH (fun _ _ => hv.not_pend) hv.done hred
      exact ⟨hI, .loc hl hf, by simp [dW]⟩
    · obtain ⟨hI', hv', hw⟩ := hv.step hS hI hp' hred
      exact ⟨hI', .node hv', by simp [dW]; omega⟩
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; cases hred

theorem LVH.exists {d : Bool} {k : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : LVH L a M E S d k)
    (hd : k.done = none) : ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ hv =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', m', hp, hred, hb⟩ := hv.exists hS hI hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨p, fp, rfl, -⟩ := hv.done (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | loc => simp [RExpr.done] at hd

theorem LVH.up {k : RExpr} (h : LVH L a M E S false k) : LVH L a M E S true k := by
  cases h with
  | node hv => exact .node (hv.up hS)
  | loc hl hf => exact .loc hl hf

theorem DFH.inert {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : DFH L a M E S d k)
    (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefH fun hd => by obtain ⟨-, p, fp, h, -⟩ := hk.done hd; exact ⟨p, fp, h⟩
    · exact hk.inert hS hI hp'
  | vd hv => exact hv.inert hS hI hp
  | vp hv =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' => exact hv.inert hS hI hp'

theorem DFH.inertRet {d : Bool} {k r₀ x k' : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : DFH L a M E S d k)
    (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefH fun hd => by obtain ⟨-, p, fp, h, -⟩ := hk.done hd; exact ⟨p, fp, h⟩
    · exact hk.inertRet hS hI hp'
  | vd hv => exact hv.inertRet hS hI hp
  | vp hv =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' => exact hv.inertRet hS hI hp'

/-- **The steps of `*(O ± I)`.** -/
theorem DFH.step {d : Bool} {k r₀ x k' : RExpr} {m' : Mem} (hI : HInv (S.bse L.target M d) E m)
    (h : DFH L a M E S d k) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ m x m') :
    ∃ d', (d = true → d' = true) ∧ HInv (S.bse L.target M d') E m' ∧ DFH L a M E S d' k' ∧
      dW S.O S.lv k' < dW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨false, by simp, hI, .node .src, by simp [dW, pW]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node d k₁ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · by_cases hpe : ∃ st e, k₁ = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hk with
        | vp hv =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨false, by simp, hI, by simpa using DFH.vp (.node hv), by simp [dW, pW]; omega⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
        | vd hv => exact (hv.not_pend rfl).elim
      · obtain ⟨rfl, p, fp, rfl, rfl, hl, hf⟩ := red_derefH (fun st e he => hpe ⟨st, e, he⟩)
          (fun hd => (hk.done hd).2) hred
        obtain ⟨rfl, -⟩ := hk.done rfl
        exact ⟨true, by simp, hI, .vd (.loc hl hf), by simp [dW]⟩
    · obtain ⟨d', hd', hI', hk', hw⟩ := hk.step hS hI hp' hred
      exact ⟨d', hd', hI', .node hk', by simp [dW]; omega⟩
  | vd hv =>
    obtain ⟨hI', hv', hw⟩ := hv.step hS hI hp hred
    exact ⟨true, by simp, hI', .vd hv', hw⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd (hS.lslotAt hI) hred
      exact ⟨true, by simp, HInv.setMem hI, .vd (hv.up hS), by simp [dW]⟩
    | pend hp' =>
      obtain ⟨hI', hv', hw⟩ := hv.step hS hI hp' hred
      exact ⟨false, by simp, hI', .vp hv', by simp [dW]; omega⟩

theorem DFH.exists {d : Bool} {k : RExpr} (hI : HInv (S.bse L.target M d) E m) (h : DFH L a M E S d k)
    (hd : k.done = none) : ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node d k₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', m', hp, hred, hb⟩ := hk.exists hS hI hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨-, p, fp, rfl, -⟩ := hk.done (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | vd hv => exact hv.exists hS hI hd
  | vp hv =>
    obtain ⟨blk, hb, hok, -⟩ := hS.lslotAt hI
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩

end

/-! ### `*(O ± I) = R` -/

section
variable {L : Linked} {a : Act} {M m : Mem} {E : List HCell} {S : IAH}

theorem AFH.nc {k : RExpr} (h : AFH L a M E S k m) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node _ hL hrR hR ht =>
    have hc := hrR.not_conflictT hR ht hL.wat
    exact not_exprConflict_two hL.nc (hrR.not_exprConflict hR) (not_kidsConflict_pair hc.2 hc.1)
  | vp _ hL hrR hR ht =>
    have hc := hrR.not_conflictT hR ht hL.wat
    exact not_exprConflict_pend' (not_exprConflict_two hL.nc (hrR.not_exprConflict hR) (not_kidsConflict_pair hc.2 hc.1))
  | done => exact VerifiedCC.Logic.not_exprConflict_val
  | pA => exact not_exprConflict_pend
  | pI => exact not_exprConflict_pend
  | pIA => exact not_exprConflict_pend' not_exprConflict_pend

variable (hS : S.OK L a M E)
include hS

/-- `R`'s tree, rebased when `I`'s store is made. -/
theorem IAH.OK.rebaseR {d d' : Bool} (hd : d = true → d' = true) {kRv : RExpr}
    (h : PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.R kRv) : PE ⟨L, a⟩ (hview (S.bse L.target M d') E) S.R kRv := by
  cases d <;> cases d' <;> simp at hd ⊢
  · exact h
  · exact h.agree hS.agR
  · exact h

omit hS in
theorem IAH.OK.lslotA (hS : S.OK L a M E) (hI : HInv (S.mA M) E m) : SlotAt m S.bI S.offI S.nI S.alI := by
  obtain ⟨blk, hb, hok, hw⟩ := slotAt_setMem (b := S.b) (off := S.off) (bs := S.bs) hS.lslot
  exact ⟨blk, by rw [hI.blocks]; exact hb, hok, hw⟩

omit hS in
theorem IAH.OK.rdone {d : Bool} (hS : S.OK L a M E) {kR kRv : RExpr} (hrR : RRel E kR kRv)
    (hR : PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.R kRv) (hd : kR.done.isSome) :
    ∃ fp, Reads fp ∧ kR = .val (.int S.v) fp := by
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨rfl, -, hf⟩ := hrR.r_done (hS.rvalB d) hR hfp
  exact ⟨fp, hf, rfl⟩

theorem IAH.OK.inert_asgN {d : Bool} (hI : HInv (S.bse L.target M d) E m) {kL kR kRv : RExpr}
    (hL : kL.done.isSome → ∃ p fp, kL = .loc p fp ∧ LeafRel E p (.blk S.b S.off .whole) ∧ WAt S.bI fp)
    (hLb : ∀ x c i t ks, kL ≠ .op (.bitField x c i) t ks) (hrR : RRel E kR kRv)
    (hR : PE ⟨L, a⟩ (hview (S.bse L.target M d) E) S.R kRv) (ht : TAvoid S.bI kRv) :
    Inert L a m (.op (.assign S.Lx S.R) S.ty [kL, kR]) :=
  hS.inert_asgH (hS.slotR hI)
    (fun hd => by
      obtain ⟨p, fp, rfl, hl, hf⟩ := hL hd
      exact ⟨p, fp, rfl, (hS.ptrToB hI hl).1, hf⟩)
    hLb (hS.rdone hrR hR) (by rw [hrR.touched_eq]; exact ht)

theorem AFH.inert {k r₀ x k' : RExpr} (h : AFH L a M E S k m) (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hI hL hrR hR ht =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_asgN hI (fun hd => (hL.done hd).2) hL.not_bitField hrR hR ht
    · exact hL.inert hS hI hp'
    · exact hrR.inert_at (hS.cellsB _) hI hR hp'
  | vp hI hL hrR hR ht =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_asgN (d := false) hI hL.done hL.not_bitField hrR hR ht
      · exact hL.inert hS (d := false) hI hp'
      · exact hrR.inert_at hS.cells hI hR hp'
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pA hI =>
    cases hp with
    | here => exact inert_pendSlotE (hS.slotR (d := true) hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pI hI =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotA hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pIA hI =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendSlotE (hS.slotR (d := false) hI)
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem AFH.inertRet {k r₀ x k' : RExpr} (h : AFH L a M E S k m) (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hI hL hrR hR ht =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_asgN hI (fun hd => (hL.done hd).2) hL.not_bitField hrR hR ht
    · exact hL.inertRet hS hI hp'
    · exact hrR.inert_ret (hS.cellsB _) hI hR hp'
  | vp hI hL hrR hR ht =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_asgN (d := false) hI hL.done hL.not_bitField hrR hR ht
      · exact hL.inertRet hS (d := false) hI hp'
      · exact hrR.inert_ret hS.cells hI hR hp'
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pA hI =>
    cases hp with
    | here => exact inert_pendSlotE (hS.slotR (d := true) hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pI hI =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotA hI)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pIA hI =>
    cases hp with
    | here => exact inert_pendCpd (hS.lslotAt hI)
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendSlotE (hS.slotR (d := false) hI)
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val

/-- **The steps of `*(O ± I) = R`.** -/
theorem AFH.step {k r₀ x k' : RExpr} {m' : Mem} (h : AFH L a M E S k m) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') : AFH L a M E S k' m' ∧ aW S.O S.lv S.R k' < aW S.O S.lv S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node (d := false) (HInv.refl M E) .src (.src hS.rfrag) (.src (good_of_pureVal hS.rval)) TAvoid.src,
        by simp [aW, dW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node d kL kR kRv m hI hL hrR hR ht =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
      · obtain ⟨rfl, p, f₁, rfl, hl, hf₁⟩ := hL.done hdone.1
        obtain ⟨f₂, hf₂, rfl⟩ := hS.rdone hrR hR hdone.2
        obtain ⟨hP, hms⟩ := hS.ptrToB hI hl
        rcases hS.asg_red (hS.slotR hI) hP hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done (hms.hInv hI).setMem, by simp [aW]⟩
        · exact ⟨.pA hI, by simp [aW]⟩
      · cases hred
        case pendLift i _ _ _ hk =>
          match i, hk with
          | 0, hk =>
            simp at hk; subst hk
            cases hL with
            | vp hv => exact ⟨by simpa using AFH.vp hI hv hrR hR ht, by simp [aW, dW]; omega⟩
            | vd hv => exact (hv.not_pend rfl).elim
          | 1, hk => simp at hk; subst hk; exact (hrR.not_pend rfl).elim
        all_goals first
          | (simp_all [RExpr.done, compoundLhs]; done)
          | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
          | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
    · obtain ⟨d', hd', hI', hL', hw⟩ := hL.step hS hI hp' hred
      exact ⟨.node hI' hL' hrR (hS.rebaseR hd' hR) ht, by simp [aW]; omega⟩
    · obtain ⟨kRv', hR', hrR', hlt, hI', ht'⟩ := hrR.stepT (hS.cellsB d) hI hR (hS.avRB d) ht hp' hred
      have h₁ := hrR.W_eq
      have h₂ := hrR'.W_eq
      exact ⟨.node hI' hL hrR' hR' ht', by simp [aW]; omega⟩
  | @vp kL kR kRv m hI hL hrR hR ht =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd (hS.lslotAt hI) hred
      exact ⟨.node (d := true) hI.setMem (.vd (hL.up hS)) hrR (hR.agree hS.agR) ht, by simp [aW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
        · obtain ⟨p, f₁, rfl, hl, hf₁⟩ := hL.done hdone.1
          obtain ⟨f₂, hf₂, rfl⟩ := hS.rdone (d := false) hrR hR hdone.2
          obtain ⟨hP, hms⟩ := hS.ptrToB (d := false) hI hl
          rcases hS.asg_red (hS.slotR (d := false) hI) hP hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
          · exact ⟨.pI (hms.hInv hI).setMem, by simp [aW]⟩
          · exact ⟨.pIA hI, by simp [aW]⟩
        · cases hred
          case pendLift i _ _ _ hk =>
            match i, hk with
            | 0, hk => simp at hk; subst hk; exact (hL.not_pend rfl).elim
            | 1, hk => simp at hk; subst hk; exact (hrR.not_pend rfl).elim
          all_goals first
            | (simp_all [RExpr.done, compoundLhs]; done)
            | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
            | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
      · obtain ⟨hI', hL', hw⟩ := hL.step hS (d := false) hI hp' hred
        exact ⟨.vp hI' hL' hrR hR ht, by simp [aW]; omega⟩
      · obtain ⟨kRv', hR', hrR', hlt, hI', ht'⟩ := hrR.stepT hS.cells hI hR hS.avR ht hp' hred
        have h₁ := hrR.W_eq
        have h₂ := hrR'.W_eq
        exact ⟨.vp hI' hL hrR' hR' ht', by simp [aW]; omega⟩
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | pA hI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendSlotE (hS.slotR (d := true) hI) hred
      exact ⟨.done hI.setMem, by simp [aW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pI hI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd (hS.lslotA hI) hred
      have h' := hI.setMem (b := S.bI) (off := S.offI) (bs := S.bsI L.target)
      rw [IAH.mA, setMem_comm hS.ne] at h'
      exact ⟨.done h', by simp [aW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pIA hI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendCpd (hS.lslotAt hI) hred
      exact ⟨.pA hI.setMem, by simp [aW]⟩
    | pend hp' =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendSlotE (hS.slotR (d := false) hI) hred
        exact ⟨.pI hI.setMem, by simp [aW]⟩
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem AFH.exists {k : RExpr} (h : AFH L a M E S k m) (hd : k.done = none) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node d kL kR kRv m hI hL hrR hR ht =>
    cases hdL : kL.done with
    | none =>
      obtain ⟨r₀, x', k', m', hp, hred, hb⟩ := hL.exists hS hI hdL
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrR.exists_red (hS.cellsB d) hI hR hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
      | some _ =>
        obtain ⟨r', m', hred⟩ := (hS.inert_asgN hI (fun hd => (hL.done hd).2) hL.not_bitField hrR hR ht).slice
          ⟨by
            intro k hk; simp at hk
            rcases hk with rfl | rfl
            · rw [hdL]; rfl
            · rw [hdR]; rfl, by simp [NodeInSlice, Ast.Expr.ty, hS.tL.1, hS.acc]⟩
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | vp hI =>
    obtain ⟨blk, hb, hok, -⟩ := hS.lslotAt hI
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd
  | pA hI =>
    obtain ⟨r', m', hr⟩ := exists_pendSlotE (L := L) (a := a) (bs := S.bs) (hS.slotR (d := true) hI)
      (.val (.int S.v) _)
    exact ⟨_, _, _, _, .here, hr, rfl⟩
  | pI hI =>
    obtain ⟨blk, hb, hok, -⟩ := hS.lslotA hI
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩
  | pIA hI =>
    obtain ⟨blk, hb, hok, -⟩ := hS.lslotAt hI
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩

omit hS in
/-- Every memory of the evaluation keeps `K` of the entry's. -/
theorem AFH.kept {K : BlockId → Prop} (hKI : ¬ K S.bI) (hKb : ¬ K S.b) {k : RExpr} (h : AFH L a M E S k m) :
    Kept K M m := by
  have hI₁ : Kept K M (S.mI L.target M) := Kept.setMem hKI _ _
  cases h with
  | src => exact Kept.refl _
  | @node d _ _ _ _ hI =>
    cases d
    · exact Kept.of_blocks hI.blocks (Nat.le_of_eq hI.next.symm)
    · exact Kept.blocks_congr hI.blocks hI.next hI₁
  | vp hI => exact Kept.of_blocks hI.blocks (Nat.le_of_eq hI.next.symm)
  | done hI => exact Kept.blocks_congr hI.blocks hI.next (hI₁.trans (Kept.setMem hKb _ _))
  | pA hI => exact Kept.blocks_congr hI.blocks hI.next hI₁
  | pI hI => exact Kept.blocks_congr hI.blocks hI.next (Kept.setMem hKb _ _)
  | pIA hI => exact Kept.of_blocks hI.blocks (Nat.le_of_eq hI.next.symm)

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {M : Mem} {E : List HCell} {S : IAH}

/-- **`*(O ± I) = R` evaluates silently** to `R`'s view value, the exit
memory both stores applied to a memory with `HInv` relative to `M`. -/
theorem reach_asgIncH (hIK : IKeep I K) (hS : S.OK L a M E) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hKI : ¬ K S.bI) (hKb : ¬ K S.b) (hI : I (.expr (.src S.A) ec k a stk M, log))
    (hk : ∀ m fp, HInv M E m → I (.expr (.val (.int S.v) fp) ec k a stk (S.mIA L.target m), log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int S.v) fp) ec k a stk (S.mIA L.target m), log)) :
    Reach (openLTS L E') I W Q (.expr (.src S.A) ec k a stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.A) ec k a stk M) rfl (AFH L a M E S) (aW S.O S.lv S.R)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m h; exact h.kept hKI hKb
  · intro r m h hd
    obtain ⟨r₀, x, k', m', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r m h hd l st hs
    obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', m', rfl, h', hw'⟩
  · intro r m h hd hI'
    cases h with
    | done hI'' =>
      obtain ⟨m₂, h₂, rfl⟩ := HInv.of_setMem hI''
      obtain ⟨m₁, h₁, rfl⟩ := HInv.of_setMem h₂
      exact hk m₁ _ h₁ hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `*(O ± I) = R;`** (naugraph.c:316,
`workperm[bucket[count[i]]++] = lab[i];`): the exit memory is both
stores applied to a memory `m` with `HInv` relative to `M`. -/
theorem reach_asgIncHStmt (hIK : IKeep I K) (hS : S.OK L a M E) {k : Cont} {stk : List Frame}
    (hKI : ¬ K S.bI) (hKb : ¬ K S.b) (hI : I (.stmt (.expr S.A) k a stk M, log))
    (h : ∀ m, HInv M E m → I (.stmt .null k a stk (S.mIA L.target m), log) →
      Reach (openLTS L E') I W Q (.stmt .null k a stk (S.mIA L.target m), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr S.A) k a stk M, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_asgIncH hIK hS notAsm_discard hKI hKb hI₀ fun m _ hm hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h m hm)

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {E : List HCell}

theorem reach_vcg_asgIncHDest (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : IAH} (hS : S.OK L A M E)
    (hdI : HeapDest m₀ M S.bI) (hd : HeapDest m₀ M S.b) (hKI : ¬ K S.bI) (hKb : ¬ K S.b)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.expr S.A) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A Sc M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) →
      FrB heap L (S.mIA L.target m₀') A Sc (S.mIA L.target M₁) →
      (∀ b', K b' → b' < (S.mIA L.target m₀').next) →
      HeapDest (S.mIA L.target m₀') (S.mIA L.target M₁) S.bI →
      HeapDest (S.mIA L.target m₀') (S.mIA L.target M₁) S.b →
      ((∀ c ∈ E, c.sb ≠ S.b) → HCells (S.mIA L.target M₁) E) →
      I (.stmt .null k A stk (S.mIA L.target M₁), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (S.mIA L.target M₁), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr S.A) k A stk M, log) := by
  refine reach_asgIncHStmt hIK hS hKI hKb hI fun M₁ hI₁ hI' => ?_
  obtain ⟨m₀', hF', hfr, hn, hq⟩ := hF.heapInv hI₁
  have hdI₁ : HeapDest m₀' M₁ S.bI := hdI.heapInv hI₁ hn
  have hd₁ : HeapDest m₀' M₁ S.b := hd.heapInv hI₁ hn
  have hFI := hF'.setMemDest hdI₁ (bytesOfInt S.nI (convInt L.target S.kl S.r)) S.offI
  have hd₂ := hd₁.setMem S.bI S.offI (S.bsI L.target)
  exact h m₀' M₁ hF' hfr hn hI₁ hq (hFI.setMemDest hd₂ (bytesOfInt S.n S.v) S.off) (by simpa [hn] using hK)
    ((hdI₁.setMem _ _ _).setMem _ _ _) (hd₂.setMem _ _ _)
    (fun hne => (((hI₁.cells hS.cells).setMem hS.lne).setMem hne)) hI'

end

end VerifiedCC.Logic.VCG
