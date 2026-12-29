/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PtrEq

/-!
# A null function pointer held as integer zero bytes

nauty's `OPTCALL(dispatch.init)` (nauty.c:455) is
`if (dispatch.init != NULL) (*dispatch.init)(...)`, and
`OPTCALL(dispatch.cleanup)` (nauty.c:530) the same test of the `cleanup`
member: tests of members of the static `dispatchvec dispatch`
(nauty.c:126), which nauty.c:272 assigns from `*options->dispatch`, on the
dense default path `dispatch_graph`, whose `init` and `cleanup` members
are explicit `NULL`s. lvcc lays such an initialiser down as integer zero
bytes (`.int 0`), not as the fragments of a pointer, and the structure
assignment keeps the bytes of these members as they are (only padding
bytes may change, `PadStore`), so `ptrVal` (which reads a whole pointer,
`ptrCellAt`) has no value for the member, and `condVal` none for the test.

A read of 8 integer bytes as a function pointer (`Mem.Decode.fnInts`)
gives the unique live exposed function block at the address they spell
(`IntToFunPtr.one`), or, with no such block there, that address with empty
provenance (`IntToFunPtr.none`); at address 0 there is no block
in a memory with a consistent placement (`MemOK.nonNullB`), so the read
gives the null pointer `.addr 0`, and leaves the memory as it is: the
bytes hold no pointer fragment, so nothing is revealed (`RevealFrags`),
and `fnInts`, unlike `ptrInts`, does not bump `ambNext`.

* `ZeroCell`, `NoZeroAddr`: the 8 zero bytes, readable, and no block at
  address 0; `load_zeroFn`, `load_zeroFn_inv`: the read, to `.addr 0`, in
  the same memory.
* `ZFn`: an lvalue `lv` of function pointer type designating such bytes;
  `ZL`, `ZC`: the forms of the evaluation of `lv`'s value and of
  `lv == q` or `lv != q` for a pure pointer `q` of value `.addr 0`
  (`NULL`); `step_ZC`, `step_ZC_exists`: their steps.
* `reach_zeroCmp`, `reach_testZero`, `reach_iteZero`: the comparison, its
  test, and the `if` statement. `reach_vcg_iteZero`: the `if` over the
  frame (`FrB`), whose memory has a consistent placement.

The comparison observes (`Red.ptrEq`, `Mem.observe`), so the
continuation's memory is the frame's with a constraint added
(`FrB.observed`), and the continuations get `Observed M M'`, as
`reach_vcg_iteC`'s do. The rules are not tagged `c_stmt`: their premises
(`ZeroCell`, the lvalue's location) are the caller's, so `c_vcg` stops at
such a statement, and the rule is applied by hand.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The read of zero bytes as a function pointer -/

/-- **The 8 bytes at offset `off` of block `b` are integer zero bytes**,
which a non-volatile read of alignment `al` may make (`ReadOK`). -/
def ZeroCell (m : Mem) (b : BlockId) (off al : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ ReadOK blk off 8 al ∧ Mem.getBytes blk off 8 = List.replicate 8 (.int 0)

/-- **No block is at address 0.** -/
def NoZeroAddr (m : Mem) : Prop := ∀ b blk, m.blocks b = some blk → blk.addr ≠ some 0

theorem _root_.VerifiedCC.Logic.MemOK.noZeroAddr {m : Mem} (h : MemOK m) : NoZeroAddr m := by
  intro b blk hb ha
  have := h.nonNullB b 0
  simp [VerifiedCC.Logic.nonNullB, hb, ha] at this

theorem NoZeroAddr.update {m : Mem} (h : NoZeroAddr m) {b : BlockId} {blk : Block} (ha : blk.addr ≠ some 0) :
    NoZeroAddr (m.update b blk) := by
  intro b' blk' hb'
  simp only [Mem.update] at hb'
  split at hb'
  · cases hb'; exact ha
  · exact h b' blk' hb'

/-- Revealing addresses gives none 0 (`ValidAddr`, `DeadAddr`). -/
theorem NoZeroAddr.revealMore {m m' : Mem} (hm : Mem.RevealMore m m') (h : NoZeroAddr m) : NoZeroAddr m' := by
  induction hm with
  | refl => exact h
  | step hr _ ih =>
    apply ih
    cases hr with
    | known => exact h
    | fresh _ _ _ hv => exact h.update (by simp; have := hv.2.1; omega)
  | dead hr _ ih =>
    apply ih
    cases hr with
    | fresh _ _ _ hv => exact h.update (by simp; have := hv.2.1; omega)
    | _ => exact h

theorem ZeroCell.byte {m : Mem} {b : BlockId} {off al : Nat} {blk : Block} (h : ZeroCell m b off al)
    (hb : m.blocks b = some blk) {i : Nat} (hi : i < 8) : blk.contents (off + i) = .int 0 := by
  obtain ⟨blk', hb', -, hbs⟩ := h
  rw [hb] at hb'; cases hb'
  have e := congrArg (fun l : List AByte => l[i]?) hbs
  simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq] at e
  exact e

/-- Zero bytes stay so in a memory that reads at least as `m` does
(`ShapeLE`: more addresses revealed). -/
theorem ZeroCell.le {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) {off al : Nat} (hz : ZeroCell m b off al) :
    ZeroCell m₁ b off al := by
  obtain ⟨blk, hb, hok, hbs⟩ := hz
  rcases h with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hg : Mem.getBytes blk₁ off 8 = Mem.getBytes blk off 8 := by simp [Mem.getBytes, hle.2.2.2.2.1]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hle
    have hal : BlkAligned blk₁ al := hok.2.2.2.2.1.le ⟨e1, e2, e3, e4, e5, e6, e7⟩
    have hobj : blk₁.isObject = blk.isObject := by simp [Block.isObject, e4]
    have hvf : blockVolFree blk₁ = blockVolFree blk := by simp [blockVolFree, e6]
    exact ⟨blk₁, h₁, ⟨hok.1, e3 ▸ hok.2.1, hobj ▸ hok.2.2.1, e1 ▸ hok.2.2.2.1, hal, hok.2.2.2.2.2.1,
      hok.2.2.2.2.2.2.1, hvf ▸ hok.2.2.2.2.2.2.2⟩, hg.trans hbs⟩

theorem ZeroCell.revealMore {m m₁ : Mem} (hm : Mem.RevealMore m m₁) {b : BlockId} {off al : Nat}
    (hz : ZeroCell m b off al) : ZeroCell m₁ b off al :=
  hz.le (shapeLE_revealMore hm b)

theorem revealFrags_zero {m m' : Mem} {n : Nat} (h : RevealFrags m (List.replicate n (.int 0)) m') : m' = m := by
  induction n generalizing m with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | other _ h' => exact ih h'

theorem revealFrags_zero_self (m : Mem) (n : Nat) : RevealFrags m (List.replicate n (.int 0)) m := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .other (by intros; simp) ih

theorem intBytes_zero (m : Mem) (n : Nat) : Mem.intBytes m (List.replicate n (.int 0)) = some (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.intBytes, List.replicate_succ, List.mapM_cons, Mem.intByte] at ih ⊢
    rw [ih]; rfl

theorem natOfBytes_zero (n : Nat) : natOfBytes (List.replicate n (0 : BitVec 8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, natOfBytes, ih]; rfl

theorem not_funCand_zero {m : Mem} (hz : NoZeroAddr m) (b : BlockId) :
    ¬ FunCand m (BitVec.ofNat 64 (natOfBytes (List.replicate 8 0))).toNat b := by
  rintro ⟨blk, hb, -, -, -, ha⟩
  rw [natOfBytes_zero] at ha
  exact hz b blk hb ha

/-- **A function pointer read of zero bytes reads the null pointer**,
leaving the memory as it is (`Decode.fnInts`, `IntToFunPtr.none`). -/
theorem load_zeroFn {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) : m.Load .fnPtr al (.blk b off ps) b off m (.ptr (.addr 0)) := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  refine .mk (resolve_at hb hok) hb ?_
  simp only [Mem.commit, Chunk.size]
  rw [hbs]
  have hd := Decode.fnInts (m := m) (bs := List.replicate 8 (.int 0)) (by simp [Mem.wholePtr, List.replicate_succ])
    (revealFrags_zero_self m 8) (intBytes_zero m 8) (.none (not_funCand_zero hz))
  rwa [natOfBytes_zero] at hd

/-- **The read has one outcome.** -/
theorem load_zeroFn_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) {b' off' : Nat} {m' : Mem} {v' : Val} (hl : m.Load .fnPtr al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m ∧ v' = .ptr (.addr 0) := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    rw [hbs] at hd
    cases hd with
    | fnWhole hw => simp [Mem.wholePtr, List.replicate_succ] at hw
    | fnInts _ hrf hi hp =>
      obtain rfl := revealFrags_zero hrf
      rw [intBytes_zero] at hi; cases hi
      cases hp with
      | none _ => exact ⟨rfl, rfl, rfl, by rw [natOfBytes_zero]; rfl⟩
      | one hc _ => exact absurd hc (not_funCand_zero hz _)
    | fnIndet _ hrf hi =>
      obtain rfl := revealFrags_zero hrf
      rw [intBytes_zero] at hi; cases hi
    | indet _ hc => exact absurd rfl hc

theorem loadV_zeroFn {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) : m.LoadV .fnPtr al (.blk b off ps) b off m (.ptr (.addr 0)) :=
  Mem.LoadV.ofLoad (load_zeroFn h hz) (by simp)

theorem loadV_zeroFn_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV .fnPtr al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m ∧ v' = .ptr (.addr 0) := by
  cases hl with
  | wide _ hl₁ hx hp =>
    obtain ⟨rfl, rfl, -⟩ := load_zeroFn_inv h hz hl₁
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hx] at hi
      rw [h.byte hb (by simpa [Chunk.size] using hi)] at hu; cases hu
  | other _ hl => exact load_zeroFn_inv h hz hl

/-! ### The operand: the value of an lvalue holding zero bytes -/

/-- **`lv` is a non-volatile lvalue of function pointer type** designating
zero bytes at offset `off` of block `b` (`ZeroCell`, whose `ReadOK` asks
the whole block to have no volatile bit, `blockVolFree`), in a memory with
no block at address 0. -/
structure ZFn (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) : Prop where
  ty : ptrTy lv.ty = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lv.ty = some (.fnPtr, al)
  vf : volFree X lv = true
  good : Good X m lv
  loc : ∃ ps, locVal X m lv = some (.blk b off ps)
  cell : ZeroCell m b off al
  nz : NoZeroAddr m

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}

theorem ZFn.done_loc (hz : ZFn X m lv b off al) {k : RExpr} (hk : PE X m lv k) (hd : k.done.isSome) :
    ∃ ps fp, k = .loc (.blk b off ps) fp ∧ Reads fp := by
  obtain ⟨ps, hloc⟩ := hz.loc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [hloc])
  rw [hloc] at hq; cases hq
  exact ⟨ps, fp, rfl, hf⟩

/-- The read of the designated cell has a step in any memory where that
cell is a readable cell of zero bytes (`ZeroCell`, `ReadOK`: alive,
aligned, in bounds) and no block is at address 0. -/
theorem ZFn.red_exists (hz : ZFn X m lv b off al) {ps : PtrSub} {fp : Footprint} (hf : Reads fp) {m₁ : Mem}
    (hc : ZeroCell m₁ b off al) (hn : NoZeroAddr m₁) :
    ∃ r' m', Red X (.op (.conv .lvalue lv cst fe rp) zty [.loc (.blk b off ps) fp]) m₁ r' m' := by
  obtain ⟨q', -, htv⟩ := ptrTy_ty hz.ty
  exact ⟨_, _, .load htv hz.acc (loadV_zeroFn hc hn) (not_writeClash_reads hf _)⟩

/-- **The steps of the read**: to `.addr 0`, the memory unchanged. -/
theorem ZFn.red_node (hz : ZFn X m lv b off al) {k : RExpr} (hk : PE X m lv k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue lv cst fe rp) zty [k]) m r' m') :
    m' = m ∧ ∃ fp, r' = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps, hloc⟩ := hz.loc
  cases hr
  case load =>
    obtain ⟨hq, hf⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lv.ty = _›
    rw [hz.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_zeroFn_inv hz.cell hz.nz ‹m.LoadV _ _ _ _ _ _ _›
    exact ⟨rfl, _, rfl, reads_append hf (by intro t ht; simp at ht; subst ht; rfl)⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals first
    | (cases hk; done)
    | (obtain ⟨_, _, h, _⟩ := hz.done_loc hk rfl; cases h; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)

theorem bfAccessed_conv {k : RExpr} {res} (h : bfAccessed (.op (.conv .lvalue lv cst fe rp) zty [k]) = some res) :
    ∃ x c i bty p fp, k = .op (.bitField x c i) bty [.loc p fp] := by
  unfold bfAccessed at h
  split at h
  · rename_i heq; cases heq; exact ⟨_, _, _, _, _, _, rfl⟩
  all_goals simp_all

/-- **The read is not undefined.** -/
theorem ZFn.not_redUB_node (hz : ZFn X m lv b off al) {k : RExpr} (hk : PE X m lv k) :
    ¬ RedUB X (.op (.conv .lvalue lv cst fe rp) zty [k]) m := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps₀, hloc⟩ := hz.loc
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
    exact hn (hz.red_exists hf (hz.cell.revealMore hrm) (hz.nz.revealMore hrm))
  | picked hrm hrc hpk hs hn =>
    obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
    obtain ⟨t, p, c, al', hrt, ha, -, hsz, hres⟩ := hrc
    simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    rw [hz.acc] at ha; cases ha
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [(hz.cell.revealMore hrm).byte hb₀ (by simp [Chunk.size] at hsz; omega)] at hu; cases hu
  | volObj hacc htv' hen hva hres hb hvt hs =>
    cases k <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hq, -⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    obtain ⟨blk, hb', hok, -⟩ := hz.cell
    rw [hb] at hb'; cases hb'
    exact not_volTouch (by simpa using namedObj_volFree hz.vf) hok.2.2.2.2.2.2.2 hvt
  | volCplxLoad hv => simp [htv] at hv
  | nullptrAccess hn => cases k <;> simp [NullptrRedex, htq] at hn
  | bitField _ hbf => cases hbf; cases hk
  | volBitField hba =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := bfAccessed_conv hba
    cases hk
  | volAgg hacc _ _ htc =>
    cases k <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    rw [htq] at htc; cases htc
  | volVa hva => cases k <;> simp [vaAccessed] at hva
end

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType}

theorem ZFn.inert_node (hz : ZFn ⟨L, a⟩ m lv b off al) {k : RExpr} (hk : PE ⟨L, a⟩ m lv k) :
    Inert L a m (.op (.conv .lvalue lv cst fe rp) zty [k]) := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all
    notVolRedex := by unfold VolRedex; split <;> simp_all
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      obtain ⟨-, -, ⟨c', hc'⟩, -⟩ := hagg
      change lv.ty.ty = _ at hc'
      rw [htq] at hc'; cases hc'
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := hz.not_redUB_node hk
    slice := fun hs => by
      obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (hs.1 _ (by simp))
      exact hz.red_exists hf hz.cell hz.nz }
end

/-! ### The forms of the operand's evaluation -/

/-- **The forms of the evaluation of `lv`'s value**: the source, the
conversion over `lv` partly evaluated, and the null pointer. -/
inductive ZL (X : Ctx) (m : Mem) (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType)
    (zcat : ValueCat) (zloc : SrcPos) : RExpr → Prop
  | src : ZL X m lv cst fe rp zty zcat zloc (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc))
  | node {k} : PE X m lv k → ZL X m lv cst fe rp zty zcat zloc (.op (.conv .lvalue lv cst fe rp) zty [k])
  | val {fp} : Reads fp → ZL X m lv cst fe rp zty zcat zloc (.val (.ptr (.addr 0)) fp)

/-- The work left in the evaluation of the operand. -/
def zlW (lv : Ast.Expr) : RExpr → Nat
  | .src _ => μ (.src lv) + 2
  | .op _ _ [k] => μ k + 1
  | _ => 0

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
  {zcat : ValueCat} {zloc : SrcPos}

theorem ZL.reads {r : RExpr} (h : ZL X m lv cst fe rp zty zcat zloc r) : Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.reads
  | val hf => exact hf

theorem ZL.not_pend {st : PendStore} {r : RExpr} (h : ZL X m lv cst fe rp zty zcat zloc (.pend st r)) : False := by
  cases h

/-- **A step at a position of the operand**: the memory unchanged, less
work. -/
theorem ZL.plug_red (hz : ZFn X m lv b off al) {r r₀ x r' : RExpr} (h : ZL X m lv cst fe rp zty zcat zloc r)
    (hp : Plug r r₀ x r') {m' : Mem} (hr : Red X r₀ m x m') :
    m' = m ∧ ZL X m lv cst fe rp zty zcat zloc r' ∧ zlW lv r' < zlW lv r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨rfl, .node (.src hz.good), by simp [zlW]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node k hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, hf⟩ := hz.red_node hk hr
      exact ⟨rfl, .val hf, by simp [zlW]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp' hr
      exact ⟨rfl, .node hk', by simp only [zlW]; omega⟩
  | val =>
    obtain ⟨rfl, -⟩ := plug_val hp
    cases hr
end

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

theorem ZL.inert_at (hz : ZFn ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem ZL.inert_ret (hz : ZFn ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨k', hp'⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The operand not done has a redex with a step.** -/
theorem ZL.progress (hz : ZFn ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    (hd : r.done = none) : ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m' := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @node k hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨ps, fp, rfl, hf⟩ := hz.done_loc hk (by simp [hdk])
      obtain ⟨r', m', hr⟩ := hz.red_exists (cst := cst) (fe := fe) (rp := rp) (zty := zty) hf hz.cell hz.nz
      exact ⟨_, _, _, _, .here, rfl, hr⟩
  | val => simp [RExpr.done] at hd
end

/-! ### The comparison -/

/-- The value of `p == q` (`o = .eq`) or `p != q` (`o = .ne`) of two equal
pointers. -/
def zcmp (o : CmpOp) : Int := if true = (o == .eq) then 1 else 0

theorem ptrEqVal_zero (m : Mem) : ptrEqVal m (.addr 0) (.addr 0) = some true := by simp [ptrEqVal]

/-- **The forms of the evaluation of `lv == q` or `lv != q`** (`o`), for
`q` (`nb`) a pure pointer expression: the source, the node with its
operands partly evaluated, and the value, in the memory with the
comparison observed. -/
inductive ZC (X : Ctx) (m : Mem) (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType)
    (zcat : ValueCat) (zloc : SrcPos) (o : CmpOp) (nb : Ast.Expr) (fe₂ : Bool) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) : RExpr → Mem → Prop
  | src : ZC X m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc
      (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc)) m
  | node {ka kb} : ZL X m lv cst fe rp zty zcat zloc ka → PE X m nb kb →
      ZC X m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc
        (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) m
  | val {fp} : Reads fp → ZC X m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc (.val (.int (zcmp o)) fp)
      (m.observe (.addr 0) (.addr 0) true)

/-- The work left in the evaluation of the comparison. -/
def zcW (lv nb : Ast.Expr) : RExpr → Nat
  | .src _ => μ (.src lv) + μ (.src nb) + 4
  | .op _ _ [ka, kb] => zlW lv ka + μ kb + 1
  | _ => 0

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
  {zcat : ValueCat} {zloc : SrcPos} {o : CmpOp} {nb : Ast.Expr} {fe₂ : Bool} {ty : QualType}

theorem getElem_pair_pendZ {ka kb r : RExpr} {i : Nat} {st : PendStore} (ha : ZL X m lv cst fe rp zty zcat zloc ka)
    (hb : PE X m nb kb) (h : [ka, kb][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hb.not_pend

/-- The node with its operands done has a step, in any memory. -/
theorem red_zcmp_exists (ho : o = .eq ∨ o = .ne) {f₁ f₂ : Footprint} (h₁ : Reads f₁) (h₂ : Reads f₂) (m₁ : Mem) :
    ∃ r' m', Red X (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty
      [.val (.ptr (.addr 0)) f₁, .val (.ptr (.addr 0)) f₂]) m₁ r' m' := by
  obtain ⟨r, hr⟩ := ptrEq_exists (m := m₁) (p := .addr 0) (q := .addr 0) trivial trivial
  exact ⟨_, _, .ptrEq ho (noConflict_reads (by simp [h₁, h₂])) (by simpa [Mem.norm] using hr)⟩

/-- **The steps of the node**: the comparison, `.addr 0` against
`.addr 0`, observed. -/
theorem red_zcmp (ho : o = .eq ∨ o = .ne) {ka kb : RExpr} (ha : ZL X m lv cst fe rp zty zcat zloc ka)
    (hb : PE X m nb kb) (hnb : ptrVal X m nb = some (.addr 0)) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) m r' m') :
    ∃ fp, r' = .val (.int (zcmp o)) fp ∧ Reads fp ∧ m' = m.observe (.addr 0) (.addr 0) true := by
  cases hr
  case ptrEq hpq =>
    cases ha with
    | val hf₁ =>
      obtain ⟨hq, hf₂⟩ := hb.ptr_inv
      rw [hnb] at hq; cases hq
      simp only [Mem.norm] at hpq ⊢
      obtain rfl := ptrEqVal_det (ptrEqVal_zero m) hpq
      exact ⟨_, rfl, reads_append hf₁ hf₂, rfl⟩
  case ptrRel => rcases ho with rfl | rfl <;> simp_all
  case cmpNullptr =>
    cases ha with
    | val =>
      rcases ‹_ ∨ _› with h | h
      · cases h
      · subst h
        cases hb with
        | val hv => exact (pureVal_ptrVal hv hnb).elim
  case pendLift => exact (getElem_pair_pendZ ha hb ‹_›).elim
  all_goals first
    | (cases ha; done)
    | simp_all [cmpFltOf, cmpCplxOf, vmStride]
end

theorem ZL.done_val {X : Ctx} {m : Mem} {lv : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
    {zcat : ValueCat} {zloc : SrcPos} {r : RExpr} (h : ZL X m lv cst fe rp zty zcat zloc r) (hd : r.done.isSome) :
    ∃ fp, r = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  cases h with
  | val hf => exact ⟨_, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {o : CmpOp} {nb : Ast.Expr} {fe₂ : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos}

theorem inert_zcmp (ho : o = .eq ∨ o = .ne) {ka kb : RExpr} (ha : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc ka)
    (hb : PE ⟨L, a⟩ m nb kb) (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) :
    Inert L a m (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) := by
  have hpr : ∀ m₁, RedInSlice L.target (L.enums a.unit)
      (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb])
        m₁ r' m' := by
    intro m₁ hs
    obtain ⟨f₁, rfl, hf₁⟩ := ha.done_val (hs.1 _ (by simp))
    obtain ⟨q, f₂, hq, hf₂, rfl⟩ := hb.done_ptr (hs.1 _ (by simp)) (by simp [hnb])
    rw [hnb] at hq; cases hq
    exact red_zcmp_exists ho hf₁ hf₂ m₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpr m⟩
  all_goals first
    | rfl
    | (intro _ _ _ _ _ _ he; cases he; done)
    | (intro _ _ _ _ hv; cases hv; done)
    | (intro _ _ _ _ _ hv; cases hv; done)
    | (intro _ _ _ _ _ _ _ hv; cases hv; done)
    | (intro _ _ hv; cases hv; done)
    | (intro _ _ _ he; cases he; simp [AggNodeIn]; done)
    | simp [VolRedex, AtomicRedex, AtomicNodeIn, VolRMWRedex]
    | skip
  intro hu
  cases hu
  all_goals first
    | exact ‹¬ ∃ _ _, _› (hpr _ ‹_›)
    | (cases ‹BFRedex _ _ _›; done)
    | simp_all [accessed, NullptrRedex, vaAccessed, compoundLhs]

theorem not_exprConflict_zcmp {ka kb : RExpr} (ha : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc ka)
    (hb : PE ⟨L, a⟩ m nb kb) :
    ¬ ExprConflict (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) :=
  not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append ha.reads hb.reads)

/-- **The steps of the evaluation of the comparison**: silent, each to a
form of `ZC` with less work. -/
theorem step_ZC {E : EnvSpec} {log : List Event} (hz : ZFn ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m' : Mem}
    (h : ZC ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m') (hd : r.done = none) {c : ExprCont}
    {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event} {st : State}
    (hs : Step L E log (.expr r c k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' c k a stk m'' ∧ ZC ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r' m'' ∧
      zcW lv nb r' < zcW lv nb r := by
  cases h with
  | src =>
    have hin : Inert L a m
        (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc)) :=
      inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node .src (.src (good_of_ptrVal hnb)), by simp [zcW, zlW]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node ka kb ha hb =>
    have hpos : ∀ r₀ x r', Plug (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty
        [ka, kb]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact inert_zcmp ho ha hb hnb
      · exact ha.inert_at hz hp'
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hb; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty
        [ka, kb]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact inert_zcmp ho ha hb hnb
      · exact ha.inert_ret hz hp'
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hb; exact he₀.inert
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_zcmp ha hb) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨ka', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨fp, rfl, hf, rfl⟩ := red_zcmp ho ha hb hnb hred
      exact ⟨.val hf, by simp [zcW]⟩
    · obtain ⟨rfl, ha', hlt⟩ := ha.plug_red hz hp' hred
      exact ⟨.node ha' hb, by simp only [zcW]; omega⟩
    · obtain ⟨rfl, hb', hlt⟩ := pe_plug_red hb hp' hred
      exact ⟨.node ha hb', by simp only [zcW]; omega⟩
  | val => simp [RExpr.done] at hd

theorem step_ZC_exists {E : EnvSpec} {log : List Event} (hz : ZFn ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m' : Mem}
    (h : ZC ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m') (hd : r.done = none) {c : ExprCont}
    {k : Cont} {stk : List Frame} : ∃ st, Step L E log (.expr r c k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node ka kb ha hb =>
    have hnc := not_exprConflict_zcmp (o := o) (fe₂ := fe₂) (ty := ty) ha hb
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := ha.progress hz hda
      exact step_of_red hnc hbi (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hb hdb
        exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨f₁, rfl, hf₁⟩ := ha.done_val (by simp [hda])
        obtain ⟨q, f₂, hq, hf₂, rfl⟩ := hb.done_ptr (by simp [hdb]) (by simp [hnb])
        rw [hnb] at hq; cases hq
        obtain ⟨r', m'', hred⟩ := red_zcmp_exists (X := ⟨L, a⟩) (lv := lv) (cst := cst) (fe := fe) (rp := rp)
          (zty := zty) (zcat := zcat) (zloc := zloc) (nb := nb) (fe₂ := fe₂) (ty := ty) ho hf₁ hf₂ m
        exact step_of_red hnc rfl .here hred
  | val => simp [RExpr.done] at hd
end

/-! ### The comparison, its test, and `if` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {o : CmpOp} {nb : Ast.Expr} {fe₂ : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame}

/-- **`lv == nb` or `lv != nb`** (`o`) runs silently to its value
`zcmp o` (1 for `==`, 0 for `!=`), in the memory with the comparison
observed. -/
theorem reach_zeroCmp (hIK : IKeep I K) (hz : ZFn ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) (hc : NotAsm c)
    (hI : I (.expr (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc))
      c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (zcmp o)) fp) c k a stk (m.observe (.addr 0) (.addr 0) true), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (zcmp o)) fp) c k a stk (m.observe (.addr 0) (.addr 0) true), log)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc))
        c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)
    nb fe₂) ty cat loc)) c k a stk m) rfl (ZC ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc) (zcW lv nb)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    cases h with
    | val => exact Kept.of_blocks rfl (Nat.le_refl _)
    | _ => exact Kept.refl _
  · intro r m' h hd; exact step_ZC_exists hz ho hnb h hd
  · intro r m' h hd l s hs; exact step_ZC hz ho hnb h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | val => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A test of `lv == nb` or `lv != nb`**: from a state whose only
successor evaluates it, to the value's only successor, `s₁` or `s₂` (of
the observed memory) as `zcmp o` is nonzero or zero. -/
theorem reach_testZero (hIK : IKeep I K) (hz : ZFn ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) (hc : NotAsm c) {s s₁ s₂ : State}
    (h₀ : Only L E log s
      (.expr (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc))
        c k a stk m))
    (hs : memOf s = some m)
    (hV : ∀ fp, Only L E log (.expr (.val (.int (zcmp o)) fp) c k a stk (m.observe (.addr 0) (.addr 0) true))
      (if zcmp o ≠ 0 then s₁ else s₂))
    (h₁ : memOf s₁ = some (m.observe (.addr 0) (.addr 0) true))
    (h₂ : memOf s₂ = some (m.observe (.addr 0) (.addr 0) true)) (hI : I (s, log))
    (ht : zcmp o ≠ 0 → I (s₁, log) → Reach (openLTS L E) I W Q (s₁, log))
    (hf : zcmp o = 0 → I (s₂, log) → Reach (openLTS L E) I W Q (s₂, log)) :
    Reach (openLTS L E) I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_zeroCmp hIK hz ho hnb hc hI₀ fun fp hI₁ => ?_
  refine Only.reachSame hIK (hV fp) rfl (by split <;> assumption) hI₁ fun hI₂ => ?_
  by_cases hx : zcmp o = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI₂ ⊢; exact hf hx hI₂
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI₂ ⊢; exact ht hx hI₂

/-- **`if (lv == nb) t else e`, `if (lv != nb) t else e`**: the branch
`zcmp o` selects (`t` for `==`, `e` for `!=`), in the observed memory. -/
theorem reach_iteZero (hIK : IKeep I K) (hz : ZFn ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {t e : Stmt}
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc) t e)
      k a stk m, log))
    (ht : zcmp o ≠ 0 → I (.stmt t k a stk (m.observe (.addr 0) (.addr 0) true), log) →
      Reach (openLTS L E) I W Q (.stmt t k a stk (m.observe (.addr 0) (.addr 0) true), log))
    (hf : zcmp o = 0 → I (.stmt e k a stk (m.observe (.addr 0) (.addr 0) true), log) →
      Reach (openLTS L E) I W Q (.stmt e k a stk (m.observe (.addr 0) (.addr 0) true), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc) t e)
        k a stk m, log) := by
  refine reach_testZero hIK (s₁ := .stmt t k a stk _) (s₂ := .stmt e k a stk _) hz ho hnb notAsm_ite
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ => ?_) rfl rfl hI ht hf
  have := only_iteV (L := L) (E := E) (log := log) (x := zcmp o) (fp := ‹_›) (t := t) (e := e) (k := k) (a := a)
    (stk := stk) (m := m.observe (.addr 0) (.addr 0) true)
  by_cases hx : zcmp o = 0 <;> simp_all

end

/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {o : CmpOp} {nb : Ast.Expr} {fe₂ : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos}

/-- **`if (lv == nb)` or `if (lv != nb)` over the frame**, `lv` a
non-volatile function pointer lvalue whose bytes are zero bytes in a block
with no volatile bit (`ZeroCell`), `nb` a pure pointer expression whose
`ptrVal` is the null pointer `.addr 0`: the frame's memory has a consistent placement, so no block
is at address 0, and the continuation takes the frame after the
comparison's observation (`FrB.observed`), with `Observed M M'`. -/
theorem reach_vcg_iteZero (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hty : ptrTy lv.ty = true)
    (hacc : accessOf L.target (L.enums A.unit) lv.ty = some (.fnPtr, al)) (hvf : volFree ⟨L, A⟩ lv = true)
    (hgood : Good ⟨L, A⟩ M lv) {ps : PtrSub} (hloc : locVal ⟨L, A⟩ M lv = some (.blk b off ps))
    (hcell : ZeroCell M b off al) (ho : o = .eq ∨ o = .ne) (hnb : ptrVal ⟨L, A⟩ M nb = some (.addr 0))
    {t e : Stmt} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc) t e)
      k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      zcmp o ≠ 0 →
      I (.stmt t k A stk M', log) → Reach (openLTS L E) I W Q (.stmt t k A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      zcmp o = 0 →
      I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc) t e)
        k A stk M, log) := by
  have hz : ZFn ⟨L, A⟩ M lv b off al := ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hcell, hF.base.ok.noZeroAddr⟩
  have hob : Observed M (M.observe (.addr 0) (.addr 0) true) :=
    Observed.observe_obsCon (p := .addr 0) (q := .addr 0) (by simpa using ObsCon.addr (m := M) (x := 0) (y := 0))
  obtain ⟨cs, hF'⟩ := hF.observed hob
  exact reach_iteZero hIK hz ho hnb hI (fun hx hI' => ht cs _ hF' hob (by simpa using hK) hx hI')
    (fun hx hI' => hf cs _ hF' hob (by simpa using hK) hx hI')

end

end VerifiedCC.Logic.VCG
