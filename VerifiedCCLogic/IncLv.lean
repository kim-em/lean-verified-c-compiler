/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncDec
import VerifiedCCLogic.CompoundLv

/-!
# `++` and `--` through an lvalue

(Sketch; the definition is normative.) `++lhs`, `--lhs`, `lhs++`, `lhs--` (C17 6.5.2.4,
6.5.3.1) for an lvalue `lhs` that `locVal` locates (a variable, `*p`, an array element `a[i]`,
a member `e.i` or `p->i`) at offset `off` of block `b`, of a non-volatile integer type other
than `_Bool` (`intTy`; not an enumerated type), with no `volatile` object declaration found
through named variables (`volFree`), whose bytes are a writable slot (`SlotAt`) holding the
integer `x` (`cellValAt`), against `Red.incDec`: the operand designates its slot (its
evaluation reads only, `PE`), then one step reads it, computes in the promoted type `ct` with
`intArith` (undefined on signed overflow, C17 6.5p5: then there is no `Red.incDec` step, only
an undefined one, so `IncL` asks for a result `r`), converts back to the operand's type and
stores. A prefix operator's value is the new value, a postfix one's the old (6.5.2.4p2,
`incVal`). It evaluates silently, and writes the new value's bytes at the location
(`setMem m b off (cpdLBytes n (convInt T kl r))`).

As `Inc` (`IncDec.lean`) for a variable, with the location and the slot of `CpdL`
(`CompoundLv.lean`). The node has one operand, so, unlike a compound assignment, there is no
read made early and held: the forms (`ISL`) are the source, the node with its operand partly
evaluated, the pending store over the value (`Red.defer`), and the value.

* `exec_incL`: the evaluation, against `C.Step`;
* `exec_incLStmt`, `exec_nullForIncL`: the statement `++lhs;` (any of the four) and a `for`
  step.

What the slot reads back, and the rest of the block, are `cellValAt_setMem_self` and
`cellValAt_setMem_disjoint` (AssignLv).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **`++`/`--` through an lvalue**, with arithmetic `k` in the promoted type `ct`: `lhs` is
located at offset `off` of block `b`, a non-volatile integer slot of kind `kl` holding `x`, and
the arithmetic gives `r` (stored as `convInt T kl r`). -/
structure IncL (X : Ctx) (m : Mem) (lhs : Ast.Expr) (inc : Bool) (k : ArithKind) (ct : QualType)
    (b off n : Nat) (s : Bool) (al : Nat) (x r : Int) (kl : IntKind) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  ity : intTy lhs.ty = true
  kind : lhs.ty.ty = .int kl
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.int n s, al)
  slot : SlotAt m b off n al
  cell : cellValAt m b off n s al = some x
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧
    intArith (if inc then .add else .sub) sg w (convInt X.L.target kc x) 1 = some r

/-- The forms of the evaluation of `++`/`--` through an lvalue, of value `v`, storing `w` into
the slot at offset `off` of block `b`, of `n` bytes. -/
inductive ISL (X : Ctx) (m : Mem) (pre inc : Bool) (lhs : Ast.Expr) (k : ArithKind) (ct : QualType) (fe : Bool)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b off n : Nat) (v w : Int) : RExpr → Mem → Prop
  | src : ISL X m pre inc lhs k ct fe ty cat loc b off n v w (.src (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) m
  | node {kk} : PE X m lhs kk →
      ISL X m pre inc lhs k ct fe ty cat loc b off n v w (.op (.incDec pre inc lhs k ct fe) ty [kk]) m
  | pend {fp} : ISL X m pre inc lhs k ct fe ty cat loc b off n v w (.pend (cpdLPend b off n w) (.val (.int v) fp)) m
  | done {fp} : ISL X m pre inc lhs k ct fe ty cat loc b off n v w (.val (.int v) fp) (setMem m b off (cpdLBytes n w))

/-! ### The pending store, for any slot -/

section
variable {L : Linked} {a : Act} {m : Mem} {b off n al : Nat}

theorem slot_inert_pend (hs : SlotAt m b off n al) {w : Int} {e : RExpr} :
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

theorem slot_red_pend (hs : SlotAt m b off n al) {w : Int} {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (cpdLPend b off n w) e) m r' m') :
    r' = e ∧ m' = setMem m b off (cpdLBytes n w) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hs
    simp only [cpdLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', cpdLPend]⟩

end

/-- `++`/`--` whose operand is partly evaluated accesses no bit-field. -/
theorem bfAccessed_incDec_PE {X : Ctx} {m : Mem} {lhs : Ast.Expr} {pre inc : Bool} {k : ArithKind} {ct : QualType}
    {fe : Bool} {ty : QualType} {kk : RExpr} {q} (hl : PE X m lhs kk)
    (h : bfAccessed (.op (.incDec pre inc lhs k ct fe) ty [kk]) = some q) : False := by
  unfold bfAccessed at h
  split at h <;> (rename_i heq; simp only [RExpr.op.injEq, reduceCtorEq, false_and, and_false,
    ExprNode.incDec.injEq, List.cons.injEq] at heq)
  · obtain ⟨-, -, rfl, -⟩ := heq; cases hl
  · cases h

/-! ### The steps of the node -/

section
variable {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType} {b off n : Nat}
  {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

theorem IncL.lhs_done (h : IncL X m lhs inc k ct b off n s al x r kl) {kk : RExpr} (hk : PE X m lhs kk)
    (hd : kk.done.isSome) : ∃ fp, Reads fp ∧ kk = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem IncL.loc_eq (h : IncL X m lhs inc k ct b off n s al x r kl) {kk : RExpr} (hl : PE X m lhs kk)
    {p : Ptr} {f : Footprint} (he : kk = .loc p f) : p = .blk b off .whole := by
  subst he
  obtain ⟨f₁, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl; rfl

theorem IncL.ty (h : IncL X m lhs inc k ct b off n s al x r kl) : lhs.ty.quals.volatile = false ∧ kl ≠ .bool := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ity
  rw [h.kind] at htk; cases htk
  exact ⟨htv, hkb⟩

/-- **The step of the node with its operand evaluated that makes a value**: the read, the
arithmetic and the store. -/
theorem IncL.red_val (h : IncL X m lhs inc k ct b off n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m (.val v' fp') m') :
    v' = .int (incVal X.L.target pre kl x r) ∧ m' = setMem m b off (cpdLBytes n (convInt X.L.target kl r)) ∧
      fp'.getLast? = some (cpdLTouch m lhs b off n s) := by
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  cases hred
  case incDec =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have htl := ‹intKindIn (X.L.enums X.act.unit) lhs.ty.ty = _›
    have hctk := ‹ct.ty = _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    rw [h.acc] at hacc; cases hacc
    obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_cellAt_inv h.cell hload
    cases hx
    rw [h.kind] at htl; cases htl
    rw [hct] at hctk; cases hctk
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨-, -, rfl⟩ := store_slot_inv (by simpa [Chunk.size] using h.slot) (encode_int n s _) hst
    exact ⟨rfl, rfl, by simp [cpdLTouch, Chunk.size]⟩
  case fincDec => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hl.not_pend.elim)

/-- The node with its operand evaluated has a step, in any memory where the slot is one holding
`x`. -/
theorem IncL.red_exists (h : IncL X m lhs inc k ct b off n s al x r kl) {pre fe : Bool} {ty : QualType}
    {kk : RExpr} (hl : PE X m lhs kk) (hd : kk.done.isSome) {m₁ : Mem} (hs : SlotAt m₁ b off n al)
    (hc : cellValAt m₁ b off n s al = some x) :
    ∃ v fp m', Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m₁ (.val v fp) m' := by
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hd
  have htl : intKindIn (X.L.enums X.act.unit) lhs.ty.ty = some kl := by rw [h.kind]; rfl
  exact ⟨_, _, _, .incDec htv h.acc htl hct hk (loadV_cellAt hc) har
    (store_slot (by simpa [Chunk.size] using hs) (encode_int n s _)) (not_writeClash_reads hf₁ _)⟩

/-- The defer of a store whose step makes it. -/
theorem IncL.defer_eq (h : IncL X m lhs inc k ct b off n s al x r kl) {w : Int} {blk₁ blk₂ : Block}
    (hb₁ : m.blocks (cpdLTouch m lhs b off n s).blk = some blk₁)
    (hb₂ : (setMem m b off (cpdLBytes n w)).blocks (cpdLTouch m lhs b off n s).blk = some blk₂) :
    (⟨(cpdLTouch m lhs b off n s).blk, (cpdLTouch m lhs b off n s).off,
        Mem.getBytes blk₂ (cpdLTouch m lhs b off n s).off (cpdLTouch m lhs b off n s).size,
        true⟩ : PendStore) = cpdLPend b off n w ∧
      (setMem m b off (cpdLBytes n w)).update (cpdLTouch m lhs b off n s).blk
        (Mem.setBytes blk₂ (cpdLTouch m lhs b off n s).off
          (Mem.getBytes blk₁ (cpdLTouch m lhs b off n s).off (cpdLTouch m lhs b off n s).size)) = m := by
  obtain ⟨blk, hb, -⟩ := h.slot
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

/-- **The steps of the node**: the store, made or deferred. -/
theorem IncL.red_node (h : IncL X m lhs inc k ct b off n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m r' m') :
    (∃ fp, r' = .val (.int (incVal X.L.target pre kl x r)) fp ∧
        m' = setMem m b off (cpdLBytes n (convInt X.L.target kl r))) ∨
      (∃ fp, r' = .pend (cpdLPend b off n (convInt X.L.target kl r)) (.val (.int (incVal X.L.target pre kl x r)) fp) ∧
        m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val hl hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨he, hm⟩ := h.defer_eq hb₁ hb₂
      exact .inr ⟨fp₀, by simp only [rmwNode]; rw [he], hm⟩
    | pendLift _ hk => exact absurd (getElem_singleton_pend hk) (fun he => by subst he; exact hl.not_pend)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The node is not undefined.** -/
theorem IncL.not_redUB (h : IncL X m lhs inc k ct b off n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) : ¬ RedUB X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m := by
  have hcell := h.cell
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl (hs.1 _ (by simp)) (slotAt_revealMore hrm h.slot)
      (cellValAt_revealMore hrm hcell)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    cases kk <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    obtain rfl := h.loc_eq hl rfl
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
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
    obtain rfl := h.loc_eq hl rfl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | nullptrAccess hn => cases kk <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba => exact bfAccessed_incDec_PE hl hba
  | volAgg hacc _ _ htc =>
    cases kk <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [h.kind] at htc
  | volVa hva => cases kk <;> simp [vaAccessed] at hva

end

/-! ### The steps of the evaluation -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType}
  {b off n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

theorem IncL.inert_node (h : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl) {pre fe : Bool} {ty : QualType}
    {kk : RExpr} (hl : PE ⟨L, a⟩ m lhs kk) : Inert L a m (.op (.incDec pre inc lhs k ct fe) ty [kk]) := by
  obtain ⟨htv, -⟩ := h.ty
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
    notUB := h.not_redUB hl
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl (hs.1 _ (by simp)) h.slot h.cell
      exact ⟨_, _, hred⟩ }

/-- **The steps of the evaluation.** -/
theorem step_ISL {E : EnvSpec} {log : List Event} (ha : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl)
    {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : ISL ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b off n (incVal L.target pre kl x r) (convInt L.target kl r) e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      ISL ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b off n (incVal L.target pre kl x r) (convInt L.target kl r) e' m'' ∧
      incW lhs e' < incW lhs e := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := good_of_locVal ha.loc
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl), by simp [incW, Wl, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kk hl =>
    have hpos : ∀ r₀ x r', Plug (.op (.incDec pre inc lhs k ct fe) ty [kk]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.incDec pre inc lhs k ct fe) ty [kk]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_single hl) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
    · rcases ha.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [incW]⟩
      · exact ⟨.pend, by simp [incW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx), by simp [incW, Wl]; omega⟩
  | @pend fp =>
    have hpos : ∀ r₀ x₀ r', Plug (.pend (cpdLPend b off n (convInt L.target kl r))
        (.val (.int (incVal L.target pre kl x r)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact slot_inert_pend ha.slot
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (cpdLPend b off n (convInt L.target kl r))
        (.val (.int (incVal L.target pre kl x r)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact slot_inert_pend ha.slot
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := slot_red_pend ha.slot hred
      exact ⟨.done, by simp [incW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_ISL_exists {E : EnvSpec} {log : List Event} (ha : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl)
    {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem} {v w : Int}
    (h : ISL ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b off n v w e m') (hd : e.done = none) {c : ExprCont}
    {kc : Cont} {stk : List Frame} : ∃ st, Step L E log (.expr e c kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kk hl =>
    have hnc := not_exprConflict_single (nd := .incDec pre inc lhs k ct fe) (ty := ty) hl
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      obtain ⟨_, _, _, hred⟩ := ha.red_exists (pre := pre) (fe := fe) (ty := ty) hl (by simp [hdl]) ha.slot ha.cell
      exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [cpdLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **`++`/`--` through an lvalue evaluates silently** to its value (`incVal`: the new value
for a prefix operator, the old for a postfix one), with the new value's bytes written at the
location. -/
theorem exec_incL {E : EnvSpec} {log : List Event} (ha : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl)
    {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (incVal L.target pre kl x r)) fp) c kc a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl r))))
      (.expr (.src (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) c kc a stk m) := by
  suffices key : ∀ e m', ISL ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b off n (incVal L.target pre kl x r)
      (convInt L.target kl r) e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (incVal L.target pre kl x r)) fp) c kc a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl r)))) (.expr e c kc a stk m') from key _ _ .src
  intro e
  induction hw : incW lhs e using Nat.strongRecOn generalizing e with
  | ind w ih =>
    intro m' h
    cases hd : e.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_ISL_exists ha h hd) (fun l st hs => (step_ISL ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_ISL ha h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

variable {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **The statement `++lhs;`** (or `--lhs;`, `lhs++;`, `lhs--;`) through an lvalue
(`++bucket[v1];`). -/
theorem exec_incLStmt {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kc : Cont}
    {stk : List Frame} (ha : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl)
    (h : Exec L E log Q (.stmt .null kc a stk (setMem m b off (cpdLBytes n (convInt L.target kl r))))) :
    Exec L E log Q (.stmt (.expr (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) kc a stk m) :=
  only_exprS.exec <| (exec_incL ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `for` step that is `++`/`--` through an lvalue**. -/
theorem exec_nullForIncL {cnd : Option Ast.Expr} {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {body : Stmt} {i : ForInit} {kc : Cont} {stk : List Frame}
    (ha : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl)
    (h : Exec L E log Q (.stmt (.for cnd (some (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) body i) kc
      a stk (setMem m b off (cpdLBytes n (convInt L.target kl r))))) :
    Exec L E log Q (.stmt .null (.loopFor cnd (some (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) body i
      kc) a stk m) :=
  exec_nullForStep (exec_incL ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

end

end VerifiedCC.Logic
