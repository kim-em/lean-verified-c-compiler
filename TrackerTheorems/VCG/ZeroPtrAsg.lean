/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtr
import TrackerTheorems.VCG.HeapFrame
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.ReachPtrCompound

/-!
# A null object pointer held as integer zero bytes, and assignments of it

nauty.c:366 is `tcp = tcnode0.next;`, the `next` member of the static
`tcnode tcnode0 = {NULL,NULL};` (nauty.c:182): integer zero bytes, as lvcc
lays down an explicit `NULL` initialiser, until nauty.c:375 stores `NULL`
into it (then the bytes are a pointer's fragments, which `ptrVal` reads). nauty.c:393 is `outfile = (options->outfile == NULL ? stdout
: options->outfile);`, where `options->outfile` is `NULL` under nauty's
`DEFAULTOPTIONS_GRAPH`, laid down as integer zero bytes. Both read 8
integer zero bytes as an object pointer. As for a function pointer
(`ZeroPtr.lean`) the read gives `.addr 0` (`IntToPtr.none`: no block at
address 0); unlike it, the read (`Decode.ptrInts`) bumps the ambiguity
counter (`Mem.bumpAmb`), so the memory changes, and the right operand is
not pure.

* `load_zeroPtr`, `loadV_zeroPtr` and their inversions: the read, to
  `.addr 0` in `m.bumpAmb`.
* `ZPtr`, `ZLP`: an object pointer lvalue designating such bytes, and the
  forms of the evaluation of its value, each with its memory.
* `RV`: the evaluation of an expression from a memory to a value in
  another, as forms with their memories (inert, closed under steps,
  progressing, kept). `ZPtr.rv` is the read; `ZPtr.rvCond` is
  `lv == q ? t : e` (`ZCP`, `CR`) for `q` a pure null pointer (its value
  `.addr 0` in every memory): under its premises, `lv`'s zero bytes and
  the null `q`, the condition is 1, so only `t` is evaluated (C17
  6.5.15p4), `t`'s evaluation itself an `RV`.
* `ZAR`, `reach_assignR`, `reach_assignRStmt`: `x = rhs` for a non-volatile
  pointer variable `x` (`AsgVar`, an object or a function pointer) and
  `rhs` evaluated by an `RV`: C17 sequences the store after the value
  computations of both operands (6.5.16p3), not after `rhs`'s side
  effects; the rule's `RV` premise is what has `rhs` run to its final
  memory `mf` first, and the store is made in `mf`.
* `reach_vcg_asgZeroPtr` (nauty.c:366): `p = lv;` for a pointer slot `p`,
  over the heap-mode frame (`FrB true`, `FrB.bumpAmb`); the slot takes
  `.addr 0`.
* `reach_vcg_asgCondZeroPtr` (nauty.c:393): `x = (lv == q ? t : e);` for a
  pointer variable `x` of a block the frame tracks only as an object (a
  static), over the heap-mode frame. The evaluation of the arm `t` is the
  named premise `PtrArm`: for nauty.c:393 it is the read of glibc's
  `stdout`, which `PtrArm.ofVar` discharges where `stdout` holds the
  fragments of a pointer to blocks shared with an address. The
  continuation runs at the exact memory after the store, over the exact
  entry memory, with `HeapFrame` from `M` (likewise in
  `reach_vcg_asgZeroPtr`).

Limits. Only `==` with `q` a pure null pointer (`lv == q`, so the arm
`t`) is covered in the conditional; `e` is never evaluated and nothing is asked of it. The case
where `lv`'s bytes are not zero (a non-null `options->outfile`, arm `e`)
is not covered: under nauty's `DEFAULTOPTIONS_GRAPH` `outfile` is `NULL`,
so that arm is not reached there. Only the heap-mode frame is covered (no
`FrB.bumpAmb` for the plain mode). The left operand is a variable. The
rules are not tagged `c_stmt`: `ZeroCell`, the lvalue's location and, at
nauty.c:393, `PtrArm` are the caller's premises. A `stdout` holding integer
bytes is not covered by `PtrArm.ofVar`: its read decodes them
(`Decode.ptrInts`) and bumps `ambNext`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- An address's fragments name no ambiguity: they join any memory. -/
theorem AmbJoin.addrFrags {M : Mem} {a : BitVec 64} : AmbJoin M (BytesAmb (ptrFrags (.addr a))) :=
  AmbJoin.none fun _ _ _ ⟨_, _, hm⟩ => by
    obtain ⟨i, -, e⟩ := List.mem_map.mp hm
    cases e

/-! ### The read of zero bytes as an object pointer -/

theorem not_cand_zero {m : Mem} (hz : NoZeroAddr m) (b : BlockId) (blk : Block) (a : Nat) :
    ¬ Cand m (BitVec.ofNat 64 (natOfBytes (List.replicate 8 0))).toNat b blk a := by
  rintro ⟨hb, -, -, -, ha, hle, -⟩
  rw [natOfBytes_zero] at hle
  have : a = 0 := by simpa using hle
  subst this
  exact hz b blk hb ha

/-- **An object pointer read of zero bytes reads the null pointer**, and
bumps the ambiguity counter (`Decode.ptrInts`, `IntToPtr.none`). -/
theorem load_zeroPtr {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) : m.Load .ptr al (.blk b off ps) b off m.bumpAmb (.ptr (.addr 0)) := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  refine .mk (resolve_at hb hok) hb ?_
  simp only [Mem.commit, Chunk.size]
  rw [hbs]
  have hd := Decode.ptrInts (m := m) (bs := List.replicate 8 (.int 0)) (by simp [Mem.wholePtr, List.replicate_succ])
    (revealFrags_zero_self m 8) (intBytes_zero m 8) (.none (not_cand_zero hz))
  rwa [natOfBytes_zero] at hd

/-- **The read has one outcome.** -/
theorem load_zeroPtr_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) {b' off' : Nat} {m' : Mem} {v' : Val} (hl : m.Load .ptr al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m.bumpAmb ∧ v' = .ptr (.addr 0) := by
  obtain ⟨blk, hb, hok, hbs⟩ := h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    rw [hbs] at hd
    cases hd with
    | ptrWhole hw => simp [Mem.wholePtr, List.replicate_succ] at hw
    | ptrInts _ hrf hi hp =>
      obtain rfl := revealFrags_zero hrf
      rw [intBytes_zero] at hi; cases hi
      cases hp with
      | none _ => exact ⟨rfl, rfl, rfl, by rw [natOfBytes_zero]; rfl⟩
      | one hc _ => exact absurd hc (not_cand_zero hz _ _ _)
      | two _ hc _ _ _ => exact absurd hc (not_cand_zero hz _ _ _)
    | ptrIndet _ hrf hi =>
      obtain rfl := revealFrags_zero hrf
      rw [intBytes_zero] at hi; cases hi
    | indet hc => exact absurd rfl hc

theorem loadV_zeroPtr {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) : m.LoadV .ptr al (.blk b off ps) b off m.bumpAmb (.ptr (.addr 0)) :=
  Mem.LoadV.ofLoad (load_zeroPtr h hz) (by simp)

theorem loadV_zeroPtr_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} (h : ZeroCell m b off al)
    (hz : NoZeroAddr m) {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV .ptr al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m.bumpAmb ∧ v' = .ptr (.addr 0) := by
  cases hl with
  | wide _ hl₁ hx hp =>
    obtain ⟨rfl, rfl, -⟩ := load_zeroPtr_inv h hz hl₁
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hx] at hi
      rw [h.byte hb (by simpa [Chunk.size] using hi)] at hu; cases hu
  | other _ hl => exact load_zeroPtr_inv h hz hl

/-! ### The operand: the value of an object pointer lvalue holding zero bytes -/

/-- **`lv` is a non-volatile lvalue of object pointer type** designating
zero bytes at offset `off` of block `b` (`ZeroCell`), in a memory with no
block at address 0: `ZFn` with the chunk `.ptr`. -/
structure ZPtr (X : Ctx) (m : Mem) (lv : Ast.Expr) (b off al : Nat) : Prop where
  ty : ptrTy lv.ty = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lv.ty = some (.ptr, al)
  vf : volFree X lv = true
  good : Good X m lv
  loc : ∃ ps, locVal X m lv = some (.blk b off ps)
  cell : ZeroCell m b off al
  nz : NoZeroAddr m

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}

theorem ZPtr.done_loc (hz : ZPtr X m lv b off al) {k : RExpr} (hk : PE X m lv k) (hd : k.done.isSome) :
    ∃ ps fp, k = .loc (.blk b off ps) fp ∧ Reads fp := by
  obtain ⟨ps, hloc⟩ := hz.loc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [hloc])
  rw [hloc] at hq; cases hq
  exact ⟨ps, fp, rfl, hf⟩

theorem ZPtr.red_exists (hz : ZPtr X m lv b off al) {ps : PtrSub} {fp : Footprint} (hf : Reads fp) {m₁ : Mem}
    (hc : ZeroCell m₁ b off al) (hn : NoZeroAddr m₁) :
    ∃ r' m', Red X (.op (.conv .lvalue lv cst fe rp) zty [.loc (.blk b off ps) fp]) m₁ r' m' := by
  obtain ⟨q', -, htv⟩ := ptrTy_ty hz.ty
  exact ⟨_, _, .load htv hz.acc (loadV_zeroPtr hc hn) (not_writeClash_reads hf _)⟩

/-- **The steps of the read**: to `.addr 0`, the ambiguity counter bumped. -/
theorem ZPtr.red_node (hz : ZPtr X m lv b off al) {k : RExpr} (hk : PE X m lv k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue lv cst fe rp) zty [k]) m r' m') :
    m' = m.bumpAmb ∧ ∃ fp, r' = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hz.ty
  obtain ⟨ps, hloc⟩ := hz.loc
  cases hr
  case load =>
    obtain ⟨hq, hf⟩ := hk.loc_inv (locVal_not_slit hloc)
    rw [hloc] at hq; cases hq
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lv.ty = _›
    rw [hz.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_zeroPtr_inv hz.cell hz.nz ‹m.LoadV _ _ _ _ _ _ _›
    exact ⟨rfl, _, rfl, reads_append hf (by intro t ht; simp at ht; subst ht; rfl)⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals first
    | (cases hk; done)
    | (obtain ⟨_, _, h, _⟩ := hz.done_loc hk rfl; cases h; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)

/-- **The read is not undefined.** -/
theorem ZPtr.not_redUB_node (hz : ZPtr X m lv b off al) {k : RExpr} (hk : PE X m lv k) :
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

theorem ZPtr.inert_node (hz : ZPtr ⟨L, a⟩ m lv b off al) {k : RExpr} (hk : PE ⟨L, a⟩ m lv k) :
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

/-- **The forms of the evaluation of `lv`'s value**, with their memories:
the source and the conversion over `lv` partly evaluated in `m`, and the
null pointer in `m.bumpAmb`. -/
inductive ZLP (X : Ctx) (m : Mem) (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType)
    (zcat : ValueCat) (zloc : SrcPos) : RExpr → Mem → Prop
  | src : ZLP X m lv cst fe rp zty zcat zloc (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) m
  | node {k} : PE X m lv k → ZLP X m lv cst fe rp zty zcat zloc (.op (.conv .lvalue lv cst fe rp) zty [k]) m
  | val {fp} : Reads fp → ZLP X m lv cst fe rp zty zcat zloc (.val (.ptr (.addr 0)) fp) m.bumpAmb

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
  {zcat : ValueCat} {zloc : SrcPos}

theorem ZLP.reads {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) : Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.reads
  | val hf => exact hf

theorem ZLP.not_pend {st : PendStore} {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc (.pend st r) m₁) :
    False := by
  cases h

theorem ZLP.not_loc {p : Ptr} {fp : Footprint} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc (.loc p fp) m₁) :
    False := by
  cases h

theorem ZLP.done_val {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) (hd : r.done.isSome) :
    m₁ = m.bumpAmb ∧ ∃ fp, r = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  cases h with
  | val hf => exact ⟨rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

/-- **A step at a position of the operand**: to a form, with less work. -/
theorem ZLP.plug_red (hz : ZPtr X m lv b off al) {r r₀ x r' : RExpr} {m₁ m' : Mem}
    (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) (hp : Plug r r₀ x r') (hr : Red X r₀ m₁ x m') :
    ZLP X m lv cst fe rp zty zcat zloc r' m' ∧ zlW lv r' < zlW lv r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hz.good), by simp [zlW]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node k hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, hf⟩ := hz.red_node hk hr
      exact ⟨.val hf, by simp [zlW]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp' hr
      exact ⟨.node hk', by simp only [zlW]; omega⟩
  | val =>
    obtain ⟨rfl, -⟩ := plug_val hp
    cases hr
end

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

theorem ZLP.inert_at (hz : ZPtr ⟨L, a⟩ m lv b off al) {r : RExpr} {m₁ : Mem}
    (h : ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc r m₁) {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨k', hp', -⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem ZLP.inert_ret (hz : ZPtr ⟨L, a⟩ m lv b off al) {r : RExpr} {m₁ : Mem}
    (h : ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc r m₁) {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') :
    Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨k', hp'⟩
    · exact hz.inert_node hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem ZLP.progress (hz : ZPtr ⟨L, a⟩ m lv b off al) {r : RExpr} {m₁ : Mem}
    (h : ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc r m₁) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₁ x m' := by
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

/-! ### A right operand that may change the memory -/

/-- **`R` is the evaluation of an expression from memory `m₀` to the value
`v` in memory `mf`**: the forms `R r m` of its partly evaluated trees `r`
with their memories `m`, each keeping `K` of `m₀`, its footprint a read
(`Reads r.touched`) and not a top-level pending store (`.pend`), inert at
every position, closed under the steps at a
position with less work `w`, with a step when not done, and done only as
`v` in `mf`. -/
structure RV (L : Linked) (a : Act) (K : BlockId → Prop) (m₀ : Mem) (R : RExpr → Mem → Prop) (w : RExpr → Nat)
    (v : Val) (mf : Mem) : Prop where
  kept : ∀ r m, R r m → Kept K m₀ m
  reads : ∀ r m, R r m → Reads r.touched
  not_pend : ∀ st r m, ¬ R (.pend st r) m
  inert : ∀ r m, R r m → ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀
  inertRet : ∀ r m, R r m → ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀
  step : ∀ r m r₀ x r' m', R r m → Plug r r₀ x r' → Red ⟨L, a⟩ r₀ m x m' → R r' m' ∧ w r' < w r
  progress : ∀ r m, R r m → r.done = none →
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m'
  done : ∀ r m, R r m → r.done.isSome → m = mf ∧ ∃ fp, r = .val v fp ∧ Reads fp
  kept_f : Kept K m₀ mf

/-- **The read of zero bytes as an object pointer** is such an evaluation,
to `.addr 0` in `m.bumpAmb`. -/
theorem ZPtr.rv {L : Linked} {a : Act} {K : BlockId → Prop} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool}
    {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} (hz : ZPtr ⟨L, a⟩ m lv b off al) :
    RV L a K m (ZLP ⟨L, a⟩ m lv cst fe rp zty zcat zloc) (zlW lv) (.ptr (.addr 0)) m.bumpAmb where
  kept r m' h := by
    cases h with
    | val => exact Kept.of_blocks rfl (Nat.le_refl _)
    | _ => exact Kept.refl _
  reads _ _ h := h.reads
  not_pend _ _ _ h := h.not_pend
  inert _ _ h _ _ _ hp := h.inert_at hz hp
  inertRet _ _ h _ _ _ hp := h.inert_ret hz hp
  step _ _ _ _ _ _ h hp hr := h.plug_red hz hp hr
  progress _ _ h hd := h.progress hz hd
  done _ _ h hd := h.done_val hd
  kept_f := Kept.of_blocks rfl (Nat.le_refl _)

/-! ### `x = rhs` for a pointer variable `x` and such a right operand -/

/-- The forms of the left operand, a variable designating block `b`. -/
def VarK (lhs : Ast.Expr) (b : BlockId) (k : RExpr) : Prop := k = .src lhs ∨ k = .loc (.blk b 0 .whole) []

/-- **The forms of the evaluation of `lhs = rhs`**, `lhs` a variable of
block `b`, the right operand evaluating by `R` from `m₀` to the pointer
`q` in `mf`: the source, the node, the pending store, and the value in
`mf` with `q`'s fragments written. -/
inductive ZAR (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (R : RExpr → Mem → Prop)
    (m₀ mf : Mem) (b : BlockId) (q : Ptr) : RExpr → Mem → Prop
  | src : ZAR lhs rhs ty cat loc R m₀ mf b q (.src (.mk (.assign lhs rhs) ty cat loc)) m₀
  | node {kl kr m} : VarK lhs b kl → R kr m → ZAR lhs rhs ty cat loc R m₀ mf b q (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {fp} : ZAR lhs rhs ty cat loc R m₀ mf b q (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) mf
  | done {fp} : ZAR lhs rhs ty cat loc R m₀ mf b q (.val (.ptr q) fp) (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q))

/-- The work left in the evaluation of the assignment. -/
def zarW (w : RExpr → Nat) (rhs : Ast.Expr) : RExpr → Nat
  | .src _ => w (.src rhs) + 4
  | .op _ _ [kl, kr] => (if kl.done.isSome then 0 else 1) + w kr + 2
  | .pend _ _ => 1
  | _ => 0

/-- **The premises on the left operand**: a non-volatile variable of
pointer type, of block `b`, accessed with chunk `c` at alignment `al`,
`c` one of the two pointer chunks: `.ptr` (an object or `void` pointer)
or `.fnPtr` (a function pointer). Both store a pointer as its 8
fragments. -/
structure AsgVar (X : Ctx) (c : Chunk) (lhs : Ast.Expr) (b al : Nat) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b
  ty : ptrTy lhs.ty = true
  vf : volFree X lhs = true
  chunk : c = .ptr ∨ c = .fnPtr
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)

section
variable {X : Ctx} {c : Chunk} {lhs : Ast.Expr} {b al : Nat}

theorem AsgVar.pe (h : AsgVar X c lhs b al) {k : RExpr} (hk : VarK lhs b k) (m : Mem) : PE X m lhs k := by
  obtain ⟨r, t, l, rfl, hr⟩ := h.var
  rcases hk with rfl | rfl
  · exact .src (.inr (.inl ⟨r, t, l, rfl, by simp [hr]⟩))
  · exact .loc hr

theorem AsgVar.varK (h : AsgVar X c lhs b al) {m : Mem} {k : RExpr} (hk : PE X m lhs k) : VarK lhs b k := by
  obtain ⟨r, t, l, rfl, hr⟩ := h.var
  rcases hk.var_cases with rfl | ⟨b', hb', rfl⟩
  · exact .inl rfl
  · rw [hr] at hb'; cases hb'; exact .inr rfl

theorem VarK.done {k : RExpr} (hk : VarK lhs b k) (hd : k.done.isSome) : k = .loc (.blk b 0 .whole) [] := by
  rcases hk with rfl | rfl
  · simp [RExpr.done] at hd
  · rfl

theorem VarK.reads {k : RExpr} (hk : VarK lhs b k) : Reads k.touched := by
  rcases hk with rfl | rfl <;> exact reads_nil

theorem AsgVar.vol (h : AsgVar X c lhs b al) : lhs.ty.quals.volatile = false ∧ ∃ q, lhs.ty.ty = .pointer q := by
  obtain ⟨q, hq, hv⟩ := ptrTy_ty h.ty; exact ⟨hv, q, hq⟩

/-- Both pointer chunks are 8 bytes wide. -/
theorem AsgVar.size (h : AsgVar X c lhs b al) : c.size = 8 := by
  rcases h.chunk with rfl | rfl <;> rfl

/-- Both pointer chunks encode a pointer as its fragments. -/
theorem AsgVar.encode (h : AsgVar X c lhs b al) (q : Ptr) : Mem.encode c (.ptr q) = some (ptrFrags q) := by
  rcases h.chunk with rfl | rfl <;> rfl
end

section
variable {L : Linked} {a : Act} {K : BlockId → Prop} {m₀ mf : Mem} {R : RExpr → Mem → Prop} {w : RExpr → Nat}
  {q : Ptr} {c : Chunk} {lhs rhs : Ast.Expr} {b al : Nat} {ty : QualType}

theorem getElem_pair_pendR (hR : RV L a K m₀ R w (.ptr q) mf) {kl kr r : RExpr} {m : Mem} {i : Nat} {st : PendStore}
    (hl : VarK lhs b kl) (hr : R kr m) (h : [kl, kr][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; rcases hl with h | h <;> cases h
  | 1, h => simp at h; subst h; exact hR.not_pend _ _ _ hr

/-- The steps of the node with its operands evaluated that make a value:
the store. -/
theorem AsgVar.red_val (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf) (hs : SlotAt mf b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    m = mf ∧ v' = .ptr q ∧ m' = VerifiedCC.Logic.setMem mf b 0 (ptrFrags q) ∧
      fp'.getLast? = some (asgLTouch mf lhs b 0 c) ∧ Reads fp'.dropLast := by
  obtain ⟨htv, q₀, hq₀⟩ := h.vol
  have hpl := h.pe hl m
  have ha := h.acc
  cases hred
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hpl; done)
    | skip
  have hacc := ‹accessOf L.target (L.enums a.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨rfl, f₂, hkr, hf₂⟩ := hR.done _ _ hr (by simp [RExpr.done])
  cases hkr
  have hkl := hl.done (by simp [RExpr.done])
  cases hkl
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv (h.size ▸ hs) (h.encode q) hst
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [asgLTouch]
  · simpa using reads_append reads_nil hf₂

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgVar.red_node (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf) (hs : SlotAt mf b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    m = mf ∧ ((∃ fp, r' = .val (.ptr q) fp ∧ m' = VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)) ∨
      (∃ fp, r' = .pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp) ∧ m' = mf)) := by
  have hpl := h.pe hl m
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, rfl, -⟩ := h.red_val hR hs hl hr hred
    exact ⟨rfl, .inl ⟨fp', rfl, rfl⟩⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₁ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, rfl, hl', -⟩ := h.red_val hR hs hl hr hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := hs
      have hlen : (ptrFrags q).length = 8 := by simp [ptrFrags_length]
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine ⟨by simp, .inr ⟨fp₀, ?_, ?_⟩⟩
      · have := getBytes_setBytes_at blk 0 (ptrFrags q)
        rw [hlen] at this
        simp [asgLPend, this, rmwNode, h.size]
      · have := setMem_revert (m := m) hb (bs := ptrFrags q) (off := 0) rfl
        simpa [hlen, h.size] using this
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendR hR hl hr hk)
  | .src _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .loc _ _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hpl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {L : Linked} {a : Act} {K : BlockId → Prop} {m₀ mf : Mem} {R : RExpr → Mem → Prop} {w : RExpr → Nat}
  {q : Ptr} {c : Chunk} {lhs rhs : Ast.Expr} {b al : Nat} {ty : QualType}

/-- The node with its operands evaluated has a step, in any memory where
the variable's bytes are a slot. -/
theorem AsgVar.red_exists (h : AsgVar ⟨L, a⟩ c lhs b al) {f₂ : Footprint} (hf₂ : Reads f₂) {m₁ : Mem}
    (hs : SlotAt m₁ b 0 8 al) :
    ∃ r' m', Red ⟨L, a⟩ (.op (.assign lhs rhs) ty [.loc (.blk b 0 .whole) [], .val (.ptr q) f₂]) m₁ r' m' := by
  obtain ⟨htv, -⟩ := h.vol
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [reads_nil, hf₂]))
    (store_slot (h.size ▸ hs) (h.encode q)) (not_writeClash_reads (reads_append reads_nil hf₂) _)⟩

/-- **The node is not undefined.** -/
theorem AsgVar.not_redUB (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf) (hs : SlotAt mf b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) :
    ¬ RedUB ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨htv, q₀, hq₀⟩ := h.vol
  have hpl := h.pe hl m
  intro hu
  cases hu with
  | placed hrm hs' hn =>
    obtain ⟨rfl, f₂, rfl, hf₂⟩ := hR.done _ _ hr (hs'.1 _ (by simp))
    obtain rfl := hl.done (hs'.1 _ (by simp))
    exact hn (h.red_exists hf₂ (slotAt_revealMore hrm hs))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs' =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, -⟩ := hR.done _ _ hr (by simp [RExpr.done])
    cases hl.done (by simp [RExpr.done])
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vf) (hs.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;> simp_all
  | bitField _ hbf => cases hbf; cases hpl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hpl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

theorem AsgVar.inert_node (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf) (hs : SlotAt mf b 0 8 al)
    {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl) (hr : R kr m) :
    Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨htv, q₀, hq₀⟩ := h.vol
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hR hs hl hr
    slice := fun hs' => by
      obtain ⟨rfl, f₂, rfl, hf₂⟩ := hR.done _ _ hr (hs'.1 _ (by simp))
      obtain rfl := hl.done (hs'.1 _ (by simp))
      exact h.red_exists hf₂ hs }

theorem red_pendPtr (hs : SlotAt mf b 0 8 al) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) mf r' m') :
    r' = .val (.ptr q) fp ∧ m' = VerifiedCC.Logic.setMem mf b 0 (ptrFrags q) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hs
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [VerifiedCC.Logic.setMem, hb', asgLPend]⟩

theorem inert_pendPtr (hs : SlotAt mf b 0 8 al) {fp : Footprint} :
    Inert L a mf (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b 0 8 al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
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

theorem not_exprConflict_nodeR (hR : RV L a K m₀ R w (.ptr q) mf) {kl kr : RExpr} {m : Mem} (hl : VarK lhs b kl)
    (hr : R kr m) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) :=
  not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads (hR.reads _ _ hr))

/-- **The steps of the evaluation of the assignment**: silent, each to a
form of `ZAR` with less work. -/
theorem step_AR {E : EnvSpec} {log : List Event} (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf)
    (h₀ : R (.src rhs) m₀) (hs : SlotAt mf b 0 8 al) {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (har : ZAR lhs rhs ty cat loc R m₀ mf b q r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm ec) {l : Option Event} {st : State} (hst : Step L E log (.expr r ec k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k a stk m'' ∧ ZAR lhs rhs ty cat loc R m₀ mf b q r' m'' ∧
      zarW w rhs r' < zarW w rhs r := by
  cases har with
  | src =>
    have hin : Inert L a m₀ (.src (.mk (.assign lhs rhs) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hst
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.inl rfl) h₀, by simp [zarW, RExpr.done]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr _ hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact h.inert_node hR hs hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' (h.pe hl m'); exact he₀.inert
      · exact hR.inert _ _ hr _ _ _ hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact h.inert_node hR hs hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' (h.pe hl m'); exact he₀.inert
      · exact hR.inertRet _ _ hr _ _ _ hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_nodeR hR hl hr) hd hc hst
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · obtain ⟨rfl, ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩⟩ := h.red_node hR hs hl hr hred
      · exact ⟨.done, by simp [zarW]⟩
      · exact ⟨.pend, by simp [zarW]⟩
    · rcases hl with rfl | rfl
      · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red (h.pe (.inl rfl) m') hp' hred
        rcases h.varK hk' with rfl | rfl
        · exact absurd hlt (Nat.lt_irrefl _)
        · exact ⟨.node (.inr rfl) hr, by simp [zarW, RExpr.done]⟩
      · obtain ⟨rfl, rfl⟩ := plug_loc hp'
        cases hred
    · obtain ⟨hr', hlt⟩ := hR.step _ _ _ _ _ _ hr hp' hred
      exact ⟨.node hl hr', by simp only [zarW]; omega⟩
  | @pend fp =>
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) r₀ x r' →
        Inert L a mf r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact inert_pendPtr hs
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend b 0 (ptrFrags q)) (.val (.ptr q) fp)) r₀ x r' →
        Inert L a mf r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact inert_pendPtr hs
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hst
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendPtr hs hred
      exact ⟨.done, by simp [zarW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_AR_exists {E : EnvSpec} {log : List Event} (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf)
    (hs : SlotAt mf b 0 8 al) {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (har : ZAR lhs rhs ty cat loc R m₀ mf b q r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr r ec k a stk m') none st := by
  cases har with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr _ hl hr =>
    have hnc := not_exprConflict_nodeR (ty := ty) (rhs := rhs) hR hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (h.pe hl m') hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := hR.progress _ _ hr hdr
        exact step_of_red hnc hbi (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨rfl, f₂, rfl, hf₂⟩ := hR.done _ _ hr (by simp [hdr])
        obtain rfl := hl.done (by simp [hdl])
        obtain ⟨r', m'', hred⟩ := h.red_exists (ty := ty) (rhs := rhs) (q := q) hf₂ hs
        exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### The Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m₀ mf : Mem} {R : RExpr → Mem → Prop} {w : RExpr → Nat} {q : Ptr} {c : Chunk} {lhs rhs : Ast.Expr}
  {b al : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`lhs = rhs`, `rhs` evaluating by `R` to `q`**, runs silently to `q`,
in `mf` with `q`'s fragments written into `lhs`'s block. -/
theorem reach_assignR (hIK : IKeep I K) (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf)
    (h₀ : R (.src rhs) m₀) (hs : SlotAt mf b 0 8 al) (hKb : ¬ K b) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m₀, log))
    (hk : ∀ fp, I (.expr (.val (.ptr q) fp) ec k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr q) fp) ec k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m₀, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m₀) rfl
    (ZAR lhs rhs ty cat loc R m₀ mf b q) (zarW w rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' har
    cases har with
    | src => exact Kept.refl _
    | node _ hr => exact hR.kept _ _ hr
    | pend => exact hR.kept_f
    | done => exact hR.kept_f.trans (Kept.setMem hKb 0 _)
  · intro r m' har hd; exact step_AR_exists h hR hs har hd
  · intro r m' har hd l st hst; exact step_AR h hR h₀ hs har hd hc hst
  · intro r m' har hd hI'
    cases har with
    | done => exact hk _ hI'
    | node _ hr =>
      simp [RExpr.done] at hd
    | _ => simp [RExpr.done] at hd

/-- **The statement `lhs = rhs;`** (`reach_assignR`). -/
theorem reach_assignRStmt (hIK : IKeep I K) (h : AsgVar ⟨L, a⟩ c lhs b al) (hR : RV L a K m₀ R w (.ptr q) mf)
    (h₀ : R (.src rhs) m₀) (hs : SlotAt mf b 0 8 al) (hKb : ¬ K b) {k : Cont} {stk : List Frame}
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m₀, log))
    (hk : I (.stmt .null k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (VerifiedCC.Logic.setMem mf b 0 (ptrFrags q)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m₀, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignR hIK h hR h₀ hs hKb notAsm_discard hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ hk

end

/-! ### `lv == q` over the object pointer read -/

theorem cellsLE_of_blocks {m₁ m : Mem} (h : m₁.blocks = m.blocks) (hc : m₁.choiceOf = m.choiceOf) :
    CellsLE m₁ m := ⟨fun b => by
  have := ShapeLE.refl m b
  unfold ShapeLE at this ⊢
  rw [h]; exact this, fun i hi => by rw [hc]; exact hi⟩

section
variable {X : Ctx} {m : Mem} {lv : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {zty : QualType}
  {zcat : ValueCat} {zloc : SrcPos}

theorem ZLP.toZL {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) :
    ZL X m₁ lv cst fe rp zty zcat zloc r := by
  cases h with
  | src => exact .src
  | node hk => exact .node hk
  | val hf => exact .val hf

theorem ZLP.blocks {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) : m₁.blocks = m.blocks := by
  cases h <;> rfl

theorem ZLP.choice {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) :
    m₁.choiceOf = m.choiceOf := by
  cases h <;> rfl

theorem ZLP.next {r : RExpr} {m₁ : Mem} (h : ZLP X m lv cst fe rp zty zcat zloc r m₁) : m₁.next = m.next := by
  cases h <;> rfl
end

/-- **The forms of the evaluation of `lv == nb` or `lv != nb`** (`o`),
`lv`'s read an object pointer read of zero bytes, with their memories:
the source in `m`; the node with the operands partly evaluated, `nb`'s in
the memory of `lv`'s form; and the value, in `m.bumpAmb` with the
comparison observed. -/
inductive ZCP (X : Ctx) (m : Mem) (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType)
    (zcat : ValueCat) (zloc : SrcPos) (o : CmpOp) (nb : Ast.Expr) (fe₂ : Bool) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) : RExpr → Mem → Prop
  | src : ZCP X m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc
      (.src (.mk (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty cat loc)) m
  | node {ka kb m₁} : ZLP X m lv cst fe rp zty zcat zloc ka m₁ → PE X m₁ nb kb →
      ZCP X m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc
        (.op (.cmp o .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) ty [ka, kb]) m₁
  | val {fp} : Reads fp → ZCP X m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc (.val (.int (zcmp o)) fp)
      (m.bumpAmb.observe (.addr 0) (.addr 0) true)

section
variable {L : Linked} {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {o : CmpOp} {nb : Ast.Expr} {fe₂ : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos}

theorem ZCP.blocks {r : RExpr} {m₁ : Mem} (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) :
    m₁.blocks = m.blocks := by
  cases h with
  | node ha _ => exact ha.blocks
  | _ => rfl

theorem ZCP.next {r : RExpr} {m₁ : Mem} (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) :
    m₁.next = m.next := by
  cases h with
  | node ha _ => exact ha.next
  | _ => rfl

theorem ZCP.reads {r : RExpr} {m₁ : Mem} (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) :
    Reads r.touched := by
  cases h with
  | src => exact reads_nil
  | node ha hb => simpa [RExpr.touched, touchedList] using reads_append ha.reads hb.reads
  | val hf => exact hf

theorem ZCP.not_pend {st : PendStore} {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc (.pend st r) m₁) : False := by
  cases h

theorem ZCP.done {r : RExpr} {m₁ : Mem} (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁)
    (hd : r.done.isSome) :
    m₁ = m.bumpAmb.observe (.addr 0) (.addr 0) true ∧ ∃ fp, r = .val (.int (zcmp o)) fp ∧ Reads fp := by
  cases h with
  | val hf => exact ⟨rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem ZCP.inert_at (hz : ZPtr ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) {r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ _ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_zcmp ho ha.toZL hb hnb'
    · exact ha.inert_at hz hp'
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hb; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem ZCP.inert_ret (hz : ZPtr ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) {r₀ x r' : RExpr}
    (hp : PlugRet r r₀ x r') : Inert L a m₁ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ _ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_zcmp ho ha.toZL hb hnb'
    · exact ha.inert_ret hz hp'
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hb; exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **A step at a position of the comparison**: to a form, with less work. -/
theorem ZCP.plug_red (hz : ZPtr ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r r₀ x r' : RExpr} {m₁ m' : Mem}
    (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) (hp : Plug r r₀ x r')
    (hr : Red ⟨L, a⟩ r₀ m₁ x m') :
    ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r' m' ∧ zcW lv nb r' < zcW lv nb r := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node .src (.src (good_of_ptrVal hnb)), by simp [zcW, zlW]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node ka kb m₁ ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ m₁ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨ka', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨fp, rfl, hf, rfl⟩ := red_zcmp ho ha.toZL hb hnb' hr
      obtain ⟨rfl, -⟩ := ha.done_val (by
        cases ha with
        | val => rfl
        | src => cases hr <;> simp_all
        | node hk =>
          exfalso
          cases hr <;> simp_all)
      exact ⟨.val hf, by simp [zcW]⟩
    · obtain ⟨ha', hlt⟩ := ha.plug_red hz hp' hr
      have hm : m'.blocks = m₁.blocks := ha'.blocks.trans ha.blocks.symm
      exact ⟨.node ha' (hb.liveLE (cellsLE_of_blocks hm (ha'.choice.trans ha.choice.symm)).liveLE), by simp only [zcW]; omega⟩
    · obtain ⟨rfl, hb', hlt⟩ := pe_plug_red hb hp' hr
      exact ⟨.node ha hb', by simp only [zcW]; omega⟩
  | val =>
    obtain ⟨rfl, -⟩ := plug_val hp
    cases hr

theorem ZCP.progress (hz : ZPtr ⟨L, a⟩ m lv b off al) (ho : o = .eq ∨ o = .ne)
    (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0)) {r : RExpr} {m₁ : Mem}
    (h : ZCP ⟨L, a⟩ m lv cst fe rp zty zcat zloc o nb fe₂ ty cat loc r m₁) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₁ x m' := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | @node ka kb m₁ ha hb =>
    have hnb' : ptrVal ⟨L, a⟩ m₁ nb = some (.addr 0) :=
      (vals_liveLE (cellsLE_of_blocks ha.blocks ha.choice).liveLE).2 _ _ hnb
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := ha.progress hz hda
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hbi, hred⟩
    | some _ =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hb hdb
        exact ⟨r₀, x, _, _, .kid (i := 1) rfl hp, he₀.not_builtin, hred⟩
      | some _ =>
        obtain ⟨-, f₁, rfl, hf₁⟩ := ha.done_val (by simp [hda])
        obtain ⟨q, f₂, hq, hf₂, rfl⟩ := hb.done_ptr (by simp [hdb]) (by simp [hnb'])
        rw [hnb'] at hq; cases hq
        obtain ⟨r', m'', hred⟩ := red_zcmp_exists (X := ⟨L, a⟩) (lv := lv) (cst := cst) (fe := fe) (rp := rp)
          (zty := zty) (zcat := zcat) (zloc := zloc) (nb := nb) (fe₂ := fe₂) (ty := ty) ho hf₁ hf₂ m₁
        exact ⟨_, _, _, _, .here, rfl, hred⟩
  | val => simp [RExpr.done] at hd

end

/-! ### `lv == q ? t : e` with the arm `t` evaluated by an `RV` -/

/-- The condition `lv == nb` of the conditional. -/
abbrev zcE (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType) (zcat : ValueCat) (zloc : SrcPos)
    (nb : Ast.Expr) (fe₂ : Bool) (cty : QualType) (ccat : ValueCat) (cloc : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq .pointer (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) nb fe₂) cty ccat cloc

/-- **The forms of the evaluation of `lv == nb ? t : e`** (under the
premises of `ZPtr.rvCond`, `lv`'s bytes zero bytes and `nb` a pure null
pointer, the condition is 1 and `t` is evaluated, C17 6.5.15p4),
the arm `t` evaluated by `Rt` from the condition's memory to `v` in `mf`:
the source in `m`, the condition partly evaluated (`ZCP`), the arm
partly evaluated (`Rt`), and the value in `mf`. -/
inductive CR (X : Ctx) (m : Mem) (lv : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (zty : QualType)
    (zcat : ValueCat) (zloc : SrcPos) (nb : Ast.Expr) (fe₂ : Bool) (cty : QualType) (ccat : ValueCat) (cloc : SrcPos)
    (t e : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (Rt : RExpr → Mem → Prop) (v : Val) (mf : Mem) :
    RExpr → Mem → Prop
  | src : CR X m lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt v mf
      (.src (.mk (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc) t e) ty cat loc)) m
  | cnd {kc m₁} : ZCP X m lv cst fe rp zty zcat zloc .eq nb fe₂ cty ccat cloc kc m₁ →
      CR X m lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt v mf
        (.op (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc) t e) ty [kc]) m₁
  | arm {fp k m₁} : Reads fp → Rt k m₁ →
      CR X m lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt v mf
        (.seqd (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc) t e) ty fp k) m₁
  | val {fp} : Reads fp → CR X m lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt v mf (.val v fp) mf

/-- The work left in the evaluation of the conditional. -/
def crW (lv nb t : Ast.Expr) (wt : RExpr → Nat) : RExpr → Nat
  | .src _ => μ (.src lv) + μ (.src nb) + 4 + wt (.src t) + 3
  | .op _ _ [k] => zcW lv nb k + wt (.src t) + 2
  | .seqd _ _ _ k => wt k + 1
  | _ => 0

theorem zcmp_eq : zcmp .eq = 1 := rfl

theorem not_arrIn_pointer {cs : Array Composite} {q : QualType} : ¬ ArrIn cs (.pointer q) := nofun

section
variable {L : Linked} {a : Act} {K : BlockId → Prop} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {nb : Ast.Expr} {fe₂ : Bool}
  {cty : QualType} {ccat : ValueCat} {cloc : SrcPos} {t e : Ast.Expr} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {Rt : RExpr → Mem → Prop} {wt : RExpr → Nat} {v : Val} {mf : Mem}

theorem RV.not_loc {m₀ : Mem} {R : RExpr → Mem → Prop} {w : RExpr → Nat} (hR : RV L a K m₀ R w v mf) {p : Ptr}
    {fp : Footprint} {m₁ : Mem} (h : R (.loc p fp) m₁) : False := by
  obtain ⟨-, fp', he, -⟩ := hR.done _ _ h (by simp [RExpr.done])
  cases he

/-- **The conditional is such an evaluation**, to the arm's value `v` in
`mf`, when the arm's evaluation is one from the memory after the
condition (`M₁`), and the conditional's result type is a pointer type.
At nauty.c:393 the arm's pointer value comes from `PtrArm`. -/
theorem ZPtr.rvCond (hz : ZPtr ⟨L, a⟩ m lv b off al) (hnb : ptrVal ⟨L, a⟩ m nb = some (.addr 0))
    {q : QualType} (hty : ty.ty = .pointer q)
    (hT : RV L a K (m.bumpAmb.observe (.addr 0) (.addr 0) true) Rt wt v mf)
    (hT₀ : Rt (.src t) (m.bumpAmb.observe (.addr 0) (.addr 0) true)) :
    RV L a K m (CR ⟨L, a⟩ m lv cst fe rp zty zcat zloc nb fe₂ cty ccat cloc t e ty cat loc Rt v mf)
      (crW lv nb t wt) v mf := by
  have ho : (CmpOp.eq) = .eq ∨ (CmpOp.eq) = .ne := .inl rfl
  have hk₁ : Kept K m (m.bumpAmb.observe (.addr 0) (.addr 0) true) := Kept.of_blocks rfl (Nat.le_refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk₁.trans hT.kept_f⟩
  · intro r m' h
    cases h with
    | src => exact Kept.refl _
    | cnd hc => exact Kept.of_blocks hc.blocks (Nat.le_of_eq hc.next.symm)
    | arm _ hk => exact hk₁.trans (hT.kept _ _ hk)
    | val => exact hk₁.trans hT.kept_f
  · intro r m' h
    cases h with
    | src => exact reads_nil
    | cnd hc => simpa [RExpr.touched, touchedList] using hc.reads
    | arm hf hk => simpa [RExpr.touched] using reads_append hf (hT.reads _ _ hk)
    | val hf => exact hf
  · intro st r m' h; cases h
  · intro r m' h r₀ x r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | cnd hc =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · refine inert_cond_op (fun st r he => by subst he; exact hc.not_pend) (fun v fp he => ?_)
          (fun p fp he => by subst he; cases hc)
        subst he
        obtain ⟨-, fp', he, -⟩ := hc.done (by simp [RExpr.done])
        cases he; exact ⟨_, rfl⟩
      · exact hc.inert_at hz ho hnb hp'
    | arm _ hk =>
      rcases plug_seqd_inv hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact inert_cond_seqd (fun st r he => by subst he; exact hT.not_pend _ _ _ hk)
          (fun p fp he => by subst he; exact hT.not_loc hk)
      · exact hT.inert _ _ hk _ _ _ hp'
    | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  · intro r m' h r₀ x r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | cnd hc =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · refine inert_cond_op (fun st r he => by subst he; exact hc.not_pend) (fun v fp he => ?_)
          (fun p fp he => by subst he; cases hc)
        subst he
        obtain ⟨-, fp', he, -⟩ := hc.done (by simp [RExpr.done])
        cases he; exact ⟨_, rfl⟩
      · exact hc.inert_ret hz ho hnb hp'
    | arm _ hk =>
      rcases plugRet_seqd_inv hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact inert_cond_seqd (fun st r he => by subst he; exact hT.not_pend _ _ _ hk)
          (fun p fp he => by subst he; exact hT.not_loc hk)
      · exact hT.inertRet _ _ hk _ _ _ hp'
    | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  · intro r m₁ r₀ x r' m' h hp hr
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      obtain ⟨rfl, rfl⟩ := red_cond_src hr
      exact ⟨.cnd .src, by simp [crW, zcW]⟩
    | @cnd kc m₁ hc =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kc', hp', rfl⟩
      · obtain ⟨v', fp, bb, rfl, hbb, rfl, rfl⟩ := red_cond_op (fun st r he => by subst he; exact hc.not_pend) hr
        obtain ⟨rfl, fp', he, hf⟩ := hc.done (by simp [RExpr.done])
        cases he
        rw [zcmp_eq] at hbb; simp [truth] at hbb; subst hbb
        refine ⟨.arm (reads_settle hf) hT₀, ?_⟩
        simp [crW, zcW]
      · obtain ⟨hc', hlt⟩ := hc.plug_red hz ho hnb hp' hr
        exact ⟨.cnd hc', by simp only [crW]; omega⟩
    | @arm fp k m₁ hf hk =>
      rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨k', hp', rfl⟩
      · obtain ⟨v', fp', g, rfl, hg, rfl, rfl⟩ := red_cond_seqd (fun st r he => by subst he; exact hT.not_pend _ _ _ hk) hr
        obtain ⟨rfl, fp'', he, hf'⟩ := hT.done _ _ hk (by simp [RExpr.done])
        cases he
        rw [hty] at hg
        rcases hg with ⟨ha, -⟩ | ⟨-, rfl⟩
        · exact absurd ha not_arrIn_pointer
        · exact ⟨.val (by simpa using reads_append hf hf'), by simp [crW]⟩
      · obtain ⟨hk', hlt⟩ := hT.step _ _ _ _ _ _ hk hp' hr
        exact ⟨.arm hf hk', by simp only [crW]; omega⟩
    | val =>
      obtain ⟨rfl, -⟩ := plug_val hp
      cases hr
  · intro r m₁ h hd
    cases h with
    | src => exact ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
    | @cnd kc m₁ hc =>
      cases hdk : kc.done with
      | none =>
        obtain ⟨r₀, x, k', m', hp, hbi, hr⟩ := hc.progress hz ho hnb hdk
        exact ⟨r₀, x, _, _, .kid (i := 0) rfl hp, hbi, hr⟩
      | some _ =>
        obtain ⟨-, fp, rfl, -⟩ := hc.done (by simp [hdk])
        exact ⟨_, _, _, _, .here, rfl, .condL (b := true) (by rw [zcmp_eq]; simp [truth])⟩
    | @arm fp k m₁ hf hk =>
      cases hdk : k.done with
      | none =>
        obtain ⟨r₀, x, k', m', hp, hbi, hr⟩ := hT.progress _ _ hk hdk
        exact ⟨r₀, x, _, _, .seqd hp, hbi, hr⟩
      | some _ =>
        obtain ⟨-, fp', rfl, -⟩ := hT.done _ _ hk (by simp [hdk])
        exact ⟨_, _, _, _, .here, rfl, .valR (.inl ⟨_, t, e, rfl⟩)
          (.inr ⟨(fun ha => by rw [hty] at ha; exact not_arrIn_pointer ha), rfl⟩)⟩
    | val => simp [RExpr.done] at hd
  · intro r m₁ h hd
    cases h with
    | val hf => exact ⟨rfl, _, rfl, hf⟩
    | _ => simp [RExpr.done] at hd

end

/-! ### Over the frame: `p = lv;` (nauty.c:366) -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`p = lv;` for a pointer slot `p` and an object pointer lvalue `lv`
whose bytes are zero bytes** (`tcp = tcnode0.next;`, nauty.c:366) over the
heap-mode frame: the read gives the null pointer and bumps the ambiguity
counter (`FrB.bumpAmb`), and the slot takes `.addr 0`. The continuation
runs at exactly that memory, `storePtrMem M.bumpAmb s.b 0 (.addr 0)`, with
the frame's entry memory `m₀` unchanged and only the slot's block written
(`HeapFrame`). -/
theorem reach_vcg_asgZeroPtr (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {lv : Ast.Expr} {b off al : Nat} (hty : ptrTy lv.ty = true)
    (hacc : accessOf L.target (L.enums A.unit) lv.ty = some (.ptr, al)) (hvf : volFree ⟨L, A⟩ lv = true)
    (hgood : Good ⟨L, A⟩ M lv) {ps : PtrSub} (hloc : locVal ⟨L, A⟩ M lv = some (.blk b off ps))
    (hcell : ZeroCell M b off al) {cst fe : Bool} {rp : List ConvKind} {zty : QualType} {zcat : ValueCat}
    {zloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l)
      (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) ty cat loc)) k A stk M, log))
    (h : FrB true L m₀ A (upd S x (.ptr (.addr 0))) (storePtrMem M.bumpAmb s.b 0 (.addr 0)) →
      HeapFrame M (storePtrMem M.bumpAmb s.b 0 (.addr 0)) [s.b] →
      I (.stmt .null k A stk (storePtrMem M.bumpAmb s.b 0 (.addr 0)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem M.bumpAmb s.b 0 (.addr 0)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l)
        (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) ty cat loc)) k A stk M, log) := by
  have hz : ZPtr ⟨L, A⟩ M lv b off al := ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hcell, hF.base.ok.noZeroAddr⟩
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hsl : SlotAt M s.b 0 8 8 := by
    have := hok.val; rw [hlay] at this; exact this.slotAt
  have hav : AsgVar ⟨L, A⟩ .ptr (.mk (.var (.local s.x)) t .lvalue l) s.b 8 :=
    ⟨⟨.local s.x, t, l, rfl, hok.loc⟩, hlo.1, volFree_local hok.vol, .inl rfl, hlo.2⟩
  exact reach_assignRStmt hIK hav (hz.rv (K := K) (cst := cst) (fe := fe) (rp := rp) (zty := zty) (zcat := zcat)
    (zloc := zloc)) .src hsl (hF.notK hK hl) hI (h (hF.bumpAmb.storePtr hl hlay (.addr 0) AmbJoin.addrFrags)
      ((HeapFrame.bumpAmb M).trans' (HeapFrame.setMem _ _ _ _) (by simp)))

end

/-! ### Over the frame: `x = lv == q ? t : e;` (nauty.c:393) -/

/-- **The evaluation of the arm `t` of pointer value `v`, from the memory
`M₁` after the condition to `mf`, over the heap-mode frame** (the named
premise of `reach_vcg_asgCondZeroPtr`): an evaluation of `t` (`RV`) from
its source; the frame carried from `M₁` to `mf` with the same entry
memory; no block written and choices only made `true` (`HeapFrame M₁ mf
[]`); every block's size, alignment, liveness, kind,
declared type and any recorded address as in `M₁` (`SameMeta`, the
facts that carry the rule's `SlotAt` to `mf`); and every block `v` names shared with an address,
so `v`'s fragments pass `StoreOK`'s sharing check even into a shared
destination (`StoreOK.encode_ptr`; the destination itself is the rule's
`SlotAt`); and `v`'s fragments may join `mf` (`AmbJoin`, as
`FrB.setMemAt` asks of the bytes stored: an ambiguous `v`'s identifier is
below `mf.ambNext`, its candidates agree with the other ambiguities of its
class, and its pair is adjacent; a block pointer or an address names no
ambiguity, so for them `amb` holds outright, `PtrArm.ofPtrVal`'s default).
For nauty.c:393 the arm is the read of glibc's `stdout`. Where `stdout`
holds the whole fragments of a pointer `v` whose blocks are shared with an
address, `PtrArm.ofVar` proves this premise, the memory unchanged. Where
it holds integer bytes (the environment may start it so, `C.EnvBytes`),
the read decodes them (`Decode.ptrInts`, which bumps `ambNext`), and no
lemma here proves the premise. -/
structure PtrArm (L : Linked) (A : Act) (K : BlockId → Prop) (S : List Scope) (M₁ : Mem) (t : Ast.Expr) (v : Ptr)
    (mf : Mem) : Prop where
  eval : ∃ R w, RV L A K M₁ R w (.ptr v) mf ∧ R (.src t) M₁
  frame : ∀ m₀', FrB true L m₀' A S M₁ → FrB true L m₀' A S mf
  heap : HeapFrame M₁ mf []
  sameMeta : ∀ b, SameMeta M₁ mf b
  shared : ∀ b₀, PtrBlock v b₀ → ∃ blk₀, mf.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true
  amb : AmbJoin mf (BytesAmb (ptrFrags v))

/-- **A pure pointer arm is a `PtrArm`**: an arm `t` whose value the pure
layer gives (`ptrVal`) evaluates in place (`PE`), the memory unchanged, so
the frame and the metadata are carried as they are; `hamb` (by default
discharged for an address or a block pointer) is `PtrArm.amb`. -/
theorem PtrArm.ofPtrVal {L : Linked} {A : Act} {K : BlockId → Prop} {S : List Scope} {M₁ : Mem} {t : Ast.Expr}
    {v : Ptr} (hv : ptrVal ⟨L, A⟩ M₁ t = some v)
    (hsh : ∀ b₀, PtrBlock v b₀ → ∃ blk₀, M₁.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true)
    (hamb : AmbJoin M₁ (BytesAmb (ptrFrags v)) := by first | exact AmbJoin.addrFrags | amb_none) :
    PtrArm L A K S M₁ t v M₁ where
  eval := ⟨fun r m => m = M₁ ∧ PE ⟨L, A⟩ M₁ t r, μ, {
    kept := by rintro r m ⟨rfl, -⟩; exact Kept.refl _
    reads := by rintro r m ⟨-, h⟩; exact h.reads
    not_pend := by rintro st r m ⟨-, h⟩; exact h.not_pend
    inert := by
      rintro r m ⟨rfl, h⟩ r₀ x r' hp
      obtain ⟨_, he₀, -⟩ := plug_PE hp h; exact he₀.inert
    inertRet := by
      rintro r m ⟨rfl, h⟩ r₀ x r' hp
      obtain ⟨_, he₀⟩ := plugRet_PE hp h; exact he₀.inert
    step := by
      rintro r m r₀ x r' m' ⟨rfl, h⟩ hp hr
      obtain ⟨rfl, h', hlt⟩ := pe_plug_red h hp hr
      exact ⟨⟨rfl, h'⟩, hlt⟩
    progress := by
      rintro r m ⟨rfl, h⟩ hd
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red h hd
      exact ⟨r₀, x, r', _, hp, he₀.not_builtin, hr⟩
    done := by
      rintro r m ⟨rfl, h⟩ hd
      obtain ⟨q, fp, hq, hf, rfl⟩ := h.done_ptr hd (by simp [hv])
      rw [hv] at hq; cases hq
      exact ⟨rfl, fp, rfl, hf⟩
    kept_f := Kept.refl _ }, rfl, .src (good_of_ptrVal hv)⟩
  frame _ hF := hF
  heap := HeapFrame.refl M₁
  sameMeta b blk hb := ⟨blk, hb, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩
  shared := hsh
  amb := hamb

/-- **The read of a non-volatile pointer variable is a `PtrArm`** (as the
read of glibc's `stdout` at nauty.c:393): the variable `r`'s block `sb`
holds a pointer cell of value `v` (`ptrCellAt`, so whole fragments of `v`),
`v`'s blocks are shared with an address, and the read is the pure layer's
(`readPtr`), so `PtrArm.ofPtrVal` applies. Only an object (or `void`)
pointer variable, accessed as `.ptr`; for an ambiguous `v`, `hamb` is the
caller's (`AmbJoin`). -/
theorem PtrArm.ofVar {L : Linked} {A : Act} {K : BlockId → Prop} {S : List Scope} {M₁ : Mem} {r : VarRef}
    {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {sb al : Nat} {v : Ptr} (hr : refBlock ⟨L, A⟩ r = some sb) (ht : ptrTy t = true)
    (hd : declVol ⟨L, A⟩ r = false) (ha : accessOf L.target (L.enums A.unit) t = some (.ptr, al))
    (hc : ptrCellAt M₁ sb 0 al = some v)
    (hsh : ∀ b₀, PtrBlock v b₀ → ∃ blk₀, M₁.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true)
    (hamb : AmbJoin M₁ (BytesAmb (ptrFrags v)) := by first | exact AmbJoin.addrFrags | amb_none) :
    PtrArm L A K S M₁ (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) v M₁ :=
  PtrArm.ofPtrVal (by simp [ptrVal, readPtr, ht, hd, hr, ha, hc]) hsh hamb

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = (lv == nb ? t : e);` for a pointer variable `x` of a block no
slot of the frame tracks but as an object** (a static, `outfile` at
nauty.c:393), `lv` an object pointer lvalue whose bytes are zero bytes
(`options->outfile`, NULL), `nb` a pure pointer of value null: the
condition is 1, so the arm `t` is evaluated (C17 6.5.15p4), by the named
premise `PtrArm` to `v`, and `v` is stored into `x`. The arm `e` is never
evaluated, and nothing is asked of it. The continuation runs at exactly
the memory `setMem mf ob 0 (ptrFrags v)`, `mf` the arm's, over the frame
whose entry memory is `setMem (addCons m₀ cs) ob 0 (ptrFrags v)`: `m₀`
with the condition's placement constraints `cs` added (`FrB.observed`),
then the same raw write, which leaves it as it is where it has no block
`ob`; only `ob` is written from `M` (`HeapFrame`). -/
theorem reach_vcg_asgCondZeroPtr (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {gr : VarRef} {gt : QualType}
    {gl : SrcPos} {ob gal : Nat} (hgr : refBlock ⟨L, A⟩ gr = some ob) (hgty : ptrTy gt = true)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var gr) gt .lvalue gl) = true)
    (hgacc : accessOf L.target (L.enums A.unit) gt = some (.ptr, gal)) (hsl : SlotAt M ob 0 8 gal)
    (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    {lv : Ast.Expr} {b off al : Nat} (hty : ptrTy lv.ty = true)
    (hacc : accessOf L.target (L.enums A.unit) lv.ty = some (.ptr, al)) (hvf : volFree ⟨L, A⟩ lv = true)
    (hgood : Good ⟨L, A⟩ M lv) {ps : PtrSub} (hloc : locVal ⟨L, A⟩ M lv = some (.blk b off ps))
    (hcell : ZeroCell M b off al) {nb : Ast.Expr} (hnb : ptrVal ⟨L, A⟩ M nb = some (.addr 0))
    {t e : Ast.Expr} {cty : QualType} {q : QualType} (hcty : cty.ty = .pointer q) {v : Ptr} {mf : Mem}
    (hArm : PtrArm L A K S (M.bumpAmb.observe (.addr 0) (.addr 0) true) t v mf)
    {cst fe fe₂ : Bool} {rp : List ConvKind} {zty : QualType} {zcat pcat ccat : ValueCat}
    {zloc ploc cloc : SrcPos} {ccty : QualType} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var gr) gt .lvalue gl)
      (.mk (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ ccty ccat cloc) t e) cty pcat ploc)) ty cat loc))
      k A stk M, log))
    (h : ∀ cs, FrB true L (setMem (addCons m₀ cs) ob 0 (ptrFrags v)) A S (setMem mf ob 0 (ptrFrags v)) →
      HeapFrame M (setMem mf ob 0 (ptrFrags v)) [ob] → I (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem mf ob 0 (ptrFrags v)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var gr) gt .lvalue gl)
        (.mk (.cond (zcE lv cst fe rp zty zcat zloc nb fe₂ ccty ccat cloc) t e) cty pcat ploc)) ty cat loc))
        k A stk M, log) := by
  have hz : ZPtr ⟨L, A⟩ M lv b off al := ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hcell, hF.base.ok.noZeroAddr⟩
  obtain ⟨⟨R, w, hT, hT₀⟩, hfr, hhf, hmeta, hsh, hamb⟩ := hArm
  have hR := hz.rvCond (cst := cst) (fe := fe) (rp := rp) (zty := zty) (zcat := zcat) (zloc := zloc) (fe₂ := fe₂)
    (cty := ccty) (ccat := ccat) (cloc := cloc) (e := e) (cat := pcat) (loc := ploc) hnb hcty hT hT₀
  have hav : AsgVar ⟨L, A⟩ .ptr (.mk (.var gr) gt .lvalue gl) ob gal :=
    ⟨⟨gr, gt, gl, rfl, hgr⟩, hgty, hgvf, .inl rfl, hgacc⟩
  have hs : SlotAt mf ob 0 8 gal := (show SlotAt (M.bumpAmb.observe (.addr 0) (.addr 0) true) ob 0 8 gal from hsl).of_sameMeta (hmeta ob)
  obtain ⟨cs, hF₁⟩ := hF.bumpAmb.observed (Observed.observe_obsCon (p := .addr 0) (q := .addr 0)
    (by simpa using ObsCon.addr (m := M.bumpAmb) (x := 0) (y := 0)))
  have hF₃ := (hfr _ hF₁).setMemAt (StoreOK.encode_ptr (encode_ptr v) hsh) hobj 0 hamb
  exact reach_assignRStmt hIK hav hR .src hs hKob hI
    (h cs hF₃ (((HeapFrame.bumpAmb M).trans' (HeapFrame.observe _ _ _ _) (Z := []) (by simp)).trans'
      (hhf.trans' (HeapFrame.setMem _ _ _ _) (Z := [ob]) (by simp)) (by simp)))

end

end VerifiedCC.Logic.VCG
