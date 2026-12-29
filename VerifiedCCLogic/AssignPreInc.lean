/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncAsg
import VerifiedCCLogic.PtrStmt

/-!
# An assignment through `*I`, `I` a pointer increment

`*--p = R` (nauty's `EMPTYSET0`, `*--es_ = 0`): an assignment whose
left operand designates the object `I` points to, for `I` a prefix or
postfix `++`/`--` on a pointer variable (as `exec_ptrIncDec`'s, `PInc`),
and `R` an operand without side effects. The operands of the assignment
are unsequenced (C17 6.5p1, 6.5.16p3); the store of `I` may be made at
once or deferred (`Red.defer`), a deferred one staying pending past the
indirection and the assignment (`Red.pendLift`, 6.5p1), and the
assignment's own store may be deferred too. Every order gives the same
result (`exec_asgPInc`): the value of `R`, with `I`'s variable updated
and `R`'s value stored in the object `I`'s value points to (the new
pointer for a prefix operator, the old for a postfix one), which is not
`I`'s variable.

As for `exec_asgInc` (IncAsg), the orders are defined (6.5p2) when no
access of `R` is to `I`'s variable (`LoadsAvoid`), and `R`'s values agree
in the memories before and after `I`'s store (`ValsAgree`).

The forms of the evaluation are by level: `I`'s (`PIF`), those of `*I`
(`PDF`, with `I`'s value known `PLV`), and of the assignment (`PAF`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- A write of bytes leaves every pointer addition as it was. -/
theorem addPtr_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (q : Ptr) (k : Int) :
    addPtr (setMem m b off bs) q k = addPtr m q k := by
  have hblk : ∀ b' o s, addPtr (setMem m b off bs) (.blk b' o s) k = addPtr m (.blk b' o s) k := by
    intro b' o s
    by_cases he : b' = b
    · subst he
      cases hb : m.blocks b' with
      | none => simp [addPtr, setMem_none hb, hb]
      | some blk =>
        simp only [addPtr, setMem_blocks_self hb, hb]
        simp [Mem.setBytes, Block.isObject]
        first | rfl | exact if_congr Iff.rfl rfl rfl
    · simp only [addPtr, setMem_blocks_ne he]
  cases q with
  | amb b₁ b₂ i s =>
    rw [addPtr_amb, addPtr_amb, hblk, setMem_choiceOf]
  | blk b' o s =>
    by_cases he : b' = b
    · subst he
      cases hb : m.blocks b' with
      | none => simp [addPtr, setMem_none hb, hb]
      | some blk =>
        simp only [addPtr, setMem_blocks_self hb, hb]
        simp [Mem.setBytes, Block.isObject]
        first | rfl | exact if_congr Iff.rfl rfl rfl
    · simp only [addPtr, setMem_blocks_ne he]
  | _ => rfl

/-- The syntax of `*I = R` and the numbers of its evaluation: `I` is
`.ptrIncDec pre inc lv sz` on the pointer variable `lv` whose cell, at
block `bx` with alignment `al`, holds `q`, moved to `q'` (`PInc`); the
object assigned is at offset `off` of block `bo`, the value of `I`;
`c`, `alA` are its access, `w` the value stored, `bs` its bytes. -/
structure PAS where
  R : Ast.Expr
  lv : Ast.Expr
  pre : Bool
  inc : Bool
  sz : Nat
  tyI : QualType
  catI : ValueCat
  locI : SrcPos
  sb : Bool
  tL : QualType
  lL : SrcPos
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  bx : BlockId
  al : Nat
  q : Ptr
  q' : Ptr
  bo : BlockId
  off : Nat
  c : Chunk
  alA : Nat
  w : Val
  bs : List AByte

namespace PAS
variable (S : PAS)

/-- `I`. -/
abbrev I : Ast.Expr := .mk (.ptrIncDec S.pre S.inc S.lv S.sz) S.tyI S.catI S.locI
/-- `*I`. -/
abbrev Lx : Ast.Expr := .mk (.deref S.I S.sb) S.tL .lvalue S.lL
/-- `*I = R`. -/
abbrev A : Ast.Expr := .mk (.assign S.Lx S.R) S.ty S.cat S.loc
/-- `I`'s value. -/
abbrev vI : Ptr := if S.pre then S.q' else S.q
/-- `I`'s pending store. -/
abbrev iP : PendStore := ptrIncPend S.bx S.q'
/-- The assignment's pending store. -/
abbrev aP : PendStore := asgLPend S.bo S.off S.bs
/-- The object assigned. -/
abbrev t : Ptr := .blk S.bo S.off .whole
/-- The memory after `I`'s store. -/
abbrev mS (m : Mem) : Mem := storePtrMem m S.bx 0 S.q'

end PAS

/-- **The premises of `*I = R`** (module documentation). -/
structure PAS.OK (L : Linked) (a : Act) (m : Mem) (S : PAS) : Prop where
  inc : PInc ⟨L, a⟩ m S.lv S.inc S.sz S.bx S.al S.q S.q'
  tgt : S.vI = S.t
  ne : S.bo ≠ S.bx
  vol : volFree ⟨L, a⟩ S.Lx = true
  acc : accessOf L.target (L.enums a.unit) S.tL = some (S.c, S.alA)
  slot : SlotAt m S.bo S.off S.c.size S.alA
  enc : Mem.encode S.c S.w = some S.bs
  val : AsgVal ⟨L, a⟩ m S.Lx S.R S.c S.w
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (S.mS m) m e₀
  avR : LoadsAvoid ⟨L, a⟩ m S.bx S.R

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : PAS)

/-- The forms of `I`, before its store. -/
inductive PIF : RExpr → Prop
  | src : PIF (.src S.I)
  | node {kl} : PE ⟨L, a⟩ m S.lv kl → PIF (.op (.ptrIncDec S.pre S.inc S.lv S.sz) S.tyI [kl])
  | pend {fp} : WAt S.bx fp → PIF (.pend S.iP (.val (.ptr S.vI) fp))

/-- The forms of `*I` with `I`'s value known. -/
inductive PLV : RExpr → Prop
  | node {fp} : WAt S.bx fp → PLV (.op (.deref S.I S.sb) S.tL [.val (.ptr S.vI) fp])
  | loc {fp} : WAt S.bx fp → PLV (.loc S.t fp)

/-- The forms of `*I`. -/
inductive PDF : RExpr → Mem → Prop
  | src : PDF (.src S.Lx) m
  | node {k} : PIF L a m S k → PDF (.op (.deref S.I S.sb) S.tL [k]) m
  | vd {k} : PLV S k → PDF k (S.mS m)
  | vp {k} : PLV S k → PDF (.pend S.iP k) m

/-- The forms of `*I = R`. -/
inductive PAF : RExpr → Mem → Prop
  | src : PAF (.src S.A) m
  | node {kL kR M} : PDF L a m S kL M → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      PAF (.op (.assign S.Lx S.R) S.ty [kL, kR]) M
  | vp {kL kR} : PLV S kL → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      PAF (.pend S.iP (.op (.assign S.Lx S.R) S.ty [kL, kR])) m
  | done {fp} : PAF (.val S.w fp) (setMem (S.mS m) S.bo S.off S.bs)
  | pA {fp} : PAF (.pend S.aP (.val S.w fp)) (S.mS m)
  | pI {fp} : PAF (.pend S.iP (.val S.w fp)) (setMem m S.bo S.off S.bs)
  | pIA {fp} : PAF (.pend S.iP (.pend S.aP (.val S.w fp))) m

end

/-! ### The work left -/

/-- In `*I`. -/
def pdW (lv : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (ew lv + 3) + 2
  | .op _ _ [k] => 2 * incW lv k + 1
  | .pend _ k => pdW lv k + 1
  | _ => 0

/-- In `*I = R`. -/
def paW (lv R : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (2 * (ew lv + 3) + 2) + ew R + 3
  | .op _ _ [kL, kR] => 2 * pdW lv kL + W kR + 2
  | .pend _ k => paW lv R k + 1
  | _ => 0

/-! ### `I` -/

/-- **The steps of the node of `I`**, with the writes of its accesses:
to its variable's block. -/
theorem PInc.red_node_wat {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}
    (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m r' m') :
    (∃ fp, WAt b fp ∧ r' = .val (.ptr (if pre then q' else q)) fp ∧ m' = storePtrMem m b 0 q') ∨
      (∃ fp, WAt b fp ∧ r' = .pend (ptrIncPend b q') (.val (.ptr (if pre then q' else q)) fp) ∧ m' = m) := by
  have hwp : ∀ st v fp, r' = .pend st (.val v fp) → WAt b fp := by
    intro st v fp he
    subst he
    generalize hr' : RExpr.pend st (.val v fp) = r'' at hred
    cases hred
    all_goals first | (cases hr'; done) | skip
    case defer =>
      simp only [RExpr.pend.injEq, RExpr.val.injEq] at hr'
      obtain ⟨-, -, rfl⟩ := hr'
      obtain ⟨-, -, hlast, hr⟩ := h.red_val hl ‹Red _ _ _ (.val _ _) _›; exact wat_of_last hlast rfl hr
    all_goals exact absurd (getElem_singleton_pend ‹_›) (fun he => by subst he; exact hl.not_pend)
  rcases h.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
  · obtain ⟨-, -, hlast, hr⟩ := h.red_val hl hred
    exact .inl ⟨fp, wat_of_last hlast rfl hr, rfl, rfl⟩
  · exact .inr ⟨fp, hwp _ _ _ rfl, rfl, rfl⟩

section
variable {L : Linked} {a : Act} {m : Mem} {S : PAS}

theorem PIF.not_done {k : RExpr} (h : PIF L a m S k) : k.done = none := by cases h <;> rfl

theorem PIF.wat {k : RExpr} (h : PIF L a m S k) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hl => simpa [RExpr.touched, touchedList] using wat_reads (bx := S.bx) hl.reads
  | pend hf => simpa [RExpr.touched] using hf

theorem PIF.nc {k : RExpr} (h : PIF L a m S k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hl => exact not_exprConflict_single hl
  | pend => exact not_exprConflict_pend

theorem PIF.not_pendLift {k : RExpr} (h : PIF L a m S k) {st : PendStore} {e : RExpr} (he : k = .pend st e) :
    st = S.iP ∧ ∃ fp, e = .val (.ptr S.vI) fp ∧ WAt S.bx fp := by
  cases h <;> cases he; exact ⟨rfl, _, rfl, ‹_›⟩

variable (hS : S.OK L a m)
include hS

theorem PIF.inert {k r₀ x k' : RExpr} (h : PIF L a m S k) (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact hS.inc.inert_node hl
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem PIF.inertRet {k r₀ x k' : RExpr} (h : PIF L a m S k) (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact hS.inc.inert_node hl
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

/-- **The steps of `I`**: to another of its forms, with less work left,
or to its value, the store made. -/
theorem PIF.step {k r₀ x k' : RExpr} {m' : Mem} (h : PIF L a m S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') :
    (m' = m ∧ PIF L a m S k' ∧ incW S.lv k' < incW S.lv k) ∨
      (∃ fp, k' = .val (.ptr S.vI) fp ∧ WAt S.bx fp ∧ m' = S.mS m) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      have hl : Good ⟨L, a⟩ m S.lv := by
        obtain ⟨rr, t, l, he, hb, -⟩ := hS.inc.var
        rw [he]; exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
      exact .inl ⟨rfl, .node (.src hl), by simp [incW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kk hl =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
    · rcases hS.inc.red_node_wat hl hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact .inr ⟨fp, rfl, hf, rfl⟩
      · exact .inl ⟨rfl, .pend hf, by simp [incW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      exact .inl ⟨rfl, .node (back hx), by simp [incW, Wl]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact .inr ⟨fp, rfl, hf, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

/-- `I` has a step. -/
theorem PIF.exists {k : RExpr} (h : PIF L a m S k) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok, -⟩ := hS.inc.slot
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk hl =>
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hS.inc.red_exists (pre := S.pre) (ty := S.tyI) hl (by simp [hdl])
        hS.inc.cell hS.inc.slot hS.inc.add
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

/-! ### `*I` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : PAS}

/-- **The indirection is inert** when its operand, once a value, is `I`'s
value. -/
theorem inert_derefP {M : Mem} {k : RExpr} (hk : k.done.isSome → ∃ fp, k = .val (.ptr S.vI) fp) :
    Inert L a M (.op (.deref S.I S.sb) S.tL [k]) := by
  have hex : ∀ M₁, (∀ k' ∈ [k], k'.done.isSome) → ∃ r' m', Red ⟨L, a⟩ (.op (.deref S.I S.sb) S.tL [k]) M₁ r' m' := by
    intro M₁ hd
    obtain ⟨fp, rfl⟩ := hk (hd k (by simp))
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

/-- The indirection's step, its operand a value: the object assigned. -/
theorem red_derefP (hS : S.OK L a m) {M M' : Mem} {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e)
    (hq : k.done.isSome → ∃ fp, k = .val (.ptr S.vI) fp ∧ WAt S.bx fp)
    (hred : Red ⟨L, a⟩ (.op (.deref S.I S.sb) S.tL [k]) M r' M') :
    M' = M ∧ ∃ fp, k = .val (.ptr S.vI) fp ∧ r' = .loc S.t fp ∧ WAt S.bx fp := by
  cases hred
  case deref => obtain ⟨_, he, hf⟩ := hq rfl; cases he; exact ⟨rfl, _, rfl, by rw [hS.tgt], hf⟩
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; exact (hk _ _ hk').elim
  all_goals simp_all [storeLhs]

/-- The memories `R` and `I`'s value forms are evaluated in: before `I`'s
store or after it. -/
def PAS.InM (m M : Mem) (S : PAS) : Prop := M = m ∨ M = S.mS m

theorem PAS.OK.agRM (hS : S.OK L a m) {M : Mem} (hM : S.InM m M) :
    ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀ := by
  rcases hM with rfl | rfl
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agR

theorem PLV.wat {k : RExpr} (h : PLV S k) : WAt S.bx k.touched := by
  cases h with
  | node hf => simpa [RExpr.touched, touchedList] using hf
  | loc hf => simpa [RExpr.touched] using hf

theorem PLV.nc {k : RExpr} (h : PLV S k) : ¬ ExprConflict k := by
  cases h with
  | node => exact not_exprConflict_one not_exprConflict_val
  | loc => exact not_exprConflict_loc

theorem PLV.not_pend {k : RExpr} (h : PLV S k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

theorem PLV.done_q {k : RExpr} (h : PLV S k) (hd : k.done.isSome) : ∃ fp, k = .loc S.t fp ∧ WAt S.bx fp := by
  cases h with
  | node => simp [RExpr.done] at hd
  | loc hf => exact ⟨_, rfl, hf⟩

theorem PLV.inert {M : Mem} {k r₀ x k' : RExpr} (h : PLV S k) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hf =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefP fun _ => ⟨_, rfl⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; exact inert_loc

theorem PLV.inertRet {M : Mem} {k r₀ x k' : RExpr} (h : PLV S k) (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hf =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefP fun _ => ⟨_, rfl⟩
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | loc => obtain ⟨rfl, -⟩ := plugRet_loc hp; exact inert_loc

theorem PLV.step (hS : S.OK L a m) {M : Mem} {k r₀ x k' : RExpr} {M' : Mem} (h : PLV S k)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') : M' = M ∧ PLV S k' ∧ pdW S.lv k' < pdW S.lv k := by
  cases h with
  | node hf =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp', rfl⟩
    · obtain ⟨rfl, fp, he, rfl, hf'⟩ := red_derefP hS (fun _ _ => by simp) (fun _ => ⟨_, rfl, hf⟩) hred
      cases he
      exact ⟨rfl, .loc hf', by simp [pdW, incW]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; cases hred

theorem PLV.exists {M : Mem} {k : RExpr} (h : PLV S k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | node => exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | loc => simp [RExpr.done] at hd

theorem PDF.inM {k : RExpr} {M : Mem} (h : PDF L a m S k M) : S.InM m M := by
  cases h with
  | src => exact .inl rfl
  | node => exact .inl rfl
  | vd => exact .inr rfl
  | vp => exact .inl rfl

theorem PDF.wat {k : RExpr} {M : Mem} (h : PDF L a m S k M) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

theorem PDF.nc {k : RExpr} {M : Mem} (h : PDF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.nc
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem PDF.done_q {k : RExpr} {M : Mem} (h : PDF L a m S k M) (hd : k.done.isSome) :
    ∃ fp, k = .loc S.t fp ∧ WAt S.bx fp ∧ M = S.mS m := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => obtain ⟨fp, rfl, hf⟩ := hv.done_q hd; exact ⟨fp, rfl, hf, rfl⟩
  | vp => simp [RExpr.done] at hd

theorem PDF.not_bitField {k : RExpr} {M : Mem} (h : PDF L a m S k M) :
    ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he
  cases h with
  | src => cases he
  | node => cases he
  | vd hv => cases hv with
    | node => cases he
    | loc => cases he
  | vp => cases he

theorem PLV.not_bitField {k : RExpr} (h : PLV S k) : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he; cases h <;> cases he

variable (hS : S.OK L a m)
include hS

theorem PDF.inert {k r₀ x k' : RExpr} {M : Mem} (h : PDF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefP fun hd => by rw [hk.not_done] at hd; cases hd
    · exact hk.inert hS hp'
  | vd hv => exact hv.inert hp
  | vp hv =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hv.inert hp'

theorem PDF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : PDF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefP fun hd => by rw [hk.not_done] at hd; cases hd
    · exact hk.inertRet hS hp'
  | vd hv => exact hv.inertRet hp
  | vp hv =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hv.inertRet hp'

/-- **The steps of `*I`.** -/
theorem PDF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : PDF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : PDF L a m S k' M' ∧ pdW S.lv k' < pdW S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src, by simp [pdW, incW]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · cases hred
      case deref => cases hk
      case pendLift i _ _ _ hk' =>
        match i, hk' with
        | 0, hk' =>
          simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
          obtain ⟨rfl, fp, rfl, hf⟩ := hk.not_pendLift rfl
          exact ⟨by simpa using PDF.vp (.node hf), by simp [pdW, incW]⟩
      all_goals first
        | (simp_all [storeLhs]; done)
        | (cases hk; done)
    · rcases hk.step hS hp' hred with ⟨rfl, hk', hw⟩ | ⟨fp, rfl, hf, rfl⟩
      · exact ⟨.node hk', by simp [pdW]; omega⟩
      · refine ⟨.vd (.node hf), ?_⟩
        cases hk <;> simp [pdW, incW]
  | vd hv =>
    obtain ⟨rfl, hv', hw⟩ := hv.step hS hp hred
    exact ⟨.vd hv', hw⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.vd hv, by simp [pdW]⟩
    | pend hp' =>
      obtain ⟨rfl, hv', hw⟩ := hv.step hS hp' hred
      exact ⟨.vp hv', by simp [pdW]; omega⟩

theorem PDF.exists {k : RExpr} {M : Mem} (h : PDF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok, -⟩ := hS.inc.slot
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ hk =>
    obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.exists hS
    exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
  | vd hv => exact hv.exists hd
  | vp hv => exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

/-! ### The assignment -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : PAS}

theorem PAS.OK.slotM (hS : S.OK L a m) {M : Mem} (hM : S.InM m M) : SlotAt M S.bo S.off S.c.size S.alA := by
  rcases hM with rfl | rfl
  · exact hS.slot
  · exact slotAt_storePtrMem hS.slot

/-- The left operand's type: a non-volatile integer type other than
`_Bool`, or a pointer type. -/
theorem PAS.OK.ty (hS : S.OK L a m) :
    S.tL.quals.volatile = false ∧ ((∃ k, S.tL.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, S.tL.ty = .pointer q) := by
  rcases hS.val with ⟨n, s, v, -, -, ht, -⟩ | ⟨q, -, -, ht, -⟩
  · obtain ⟨k, hk, hb, hv⟩ := intTy_ty ht; exact ⟨hv, .inl ⟨k, hk, hb⟩⟩
  · obtain ⟨q', hq, hv⟩ := ptrTy_ty ht; exact ⟨hv, .inr ⟨q', hq⟩⟩

theorem PAS.OK.len (hS : S.OK L a m) : S.bs.length = S.c.size := by
  have he := hS.enc
  rcases hS.val with ⟨n, s, v, hc, hw, -⟩ | ⟨q, hc, hw, -⟩
  · rw [hc] at he ⊢; rw [hw] at he; exact encode_length he (.inl ⟨n, s, v, rfl, rfl⟩)
  · rw [hw] at he; exact encode_length he (.inr ⟨q, hc, rfl⟩)

theorem PAS.OK.rhs_good (hS : S.OK L a m) : Good ⟨L, a⟩ m S.R := by
  rcases hS.val with ⟨n, s, v, -, -, -, hr⟩ | ⟨q, -, -, -, hr⟩
  · exact .inl (by simp [hr])
  · exact .inr (.inr (.inl (by simp [hr])))

theorem PAS.OK.rhs_done (hS : S.OK L a m) {kr : RExpr} (hk : PE ⟨L, a⟩ m S.R kr) (hd : kr.done.isSome) :
    ∃ fp, Reads fp ∧ kr = .val S.w fp := by
  rcases hS.val with ⟨n, s, v, -, hw, -, hr⟩ | ⟨q, -, hw, -, hr⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_val hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, by rw [hw]⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_ptr hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, by rw [hw]⟩

/-- The assignment's step that makes a value: the store. -/
theorem PAS.OK.red_asgVal (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {w : Val} (hw : S.w = w) {R : Ast.Expr} {f₁ f₂ : Footprint} {v' : Val} {fp' : Footprint} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [.loc S.t f₁, .val w f₂]) M (.val v' fp') M') :
    v' = w ∧ M' = setMem M S.bo S.off S.bs ∧ fp'.getLast? = some (asgLTouch M S.Lx S.bo S.off S.c) := by
  obtain ⟨htv, hty⟩ := hS.ty
  have ha := hS.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | skip
  have hacc := ‹accessOf L.target (L.enums a.unit) _ = some _›
  have hst := ‹M.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty] at hacc
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv hsl (hw ▸ hS.enc) hst
  exact ⟨rfl, rfl, by simp [asgLTouch]⟩

/-- **The assignment's steps**, its operands evaluated: the store, made
or deferred. -/
theorem PAS.OK.red_asg (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {w : Val} (hw : S.w = w) {R : Ast.Expr} {f₁ f₂ : Footprint} {r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [.loc S.t f₁, .val w f₂]) M r' M') :
    (∃ fp, r' = .val w fp ∧ M' = setMem M S.bo S.off S.bs) ∨
      (∃ fp, r' = .pend S.aP (.val w fp) ∧ M' = M) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := hS.red_asgVal hsl hw hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl' hnc hin hlast hww hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := hS.red_asgVal hsl hw hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := hsl
      have hlen := hS.len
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
when its operands, once evaluated, are the object and `w`, and the left
one's writes are to `I`'s variable only, not the object assigned. -/
theorem PAS.OK.inert_asg (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {kL kR : RExpr} (hL : kL.done.isSome → ∃ fp, kL = .loc S.t fp ∧ WAt S.bx fp)
    (hLb : ∀ x c i t ks, kL ≠ .op (.bitField x c i) t ks)
    (hR : PE ⟨L, a⟩ m S.R kR) (htR : TAvoid S.bx kR) :
    Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) := by
  obtain ⟨htv, hty⟩ := hS.ty
  have hex : ∀ M₁, SlotAt M₁ S.bo S.off S.c.size S.alA → (∀ k ∈ [kL, kR], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.assign S.Lx S.R) S.ty [kL, kR]) M₁ r' m' := by
    intro M₁ hs hd
    obtain ⟨f₁, rfl, hf₁⟩ := hL (hd kL (by simp))
    obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR (hd kR (by simp))
    have hc := not_conflict_avoid hf₂ (fun t ht => htR t (by simpa [RExpr.touched] using ht)) hf₁
    refine ⟨_, _, .assign htv hS.acc (noConflict_pair hc.2 hc.1) (store_slot hs hS.enc) ?_⟩
    exact not_writeClash_wat (wat_append hf₁ (wat_reads hf₂)) hS.ne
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
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, Ast.Expr.ty, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (slotAt_revealMore hrm hsl) hs.1)
      | picked _ hrc =>
        obtain ⟨_, _, _, _, hrt, -⟩ := hrc
        simp [readTarget] at hrt
      | volObj hacc htv' hen hva hres hb₁ hvt hs =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨f₁', hkl, -⟩ := hL (by simp [RExpr.done])
        cases hkl
        obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
        exact not_volTouch (by simpa using namedObj_volFree hS.vol) (hsl.nonvol hb₁) hvt
      | volCplxStore hvol => simp [htv, Ast.Expr.ty] at hvol
      | nullptrAccess hn =>
        cases kL <;> cases kR <;> simp only [NullptrRedex] at hn <;>
          (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [PAS.Lx, Ast.Expr.ty])
      | bitField _ hbf => cases hbf; exact hLb _ _ _ _ _ rfl
      | volBitField hba =>
        obtain ⟨x, c, i, t, ks, rfl⟩ := bfAccessed_assign hba
        exact hLb _ _ _ _ _ rfl
      | volAgg hacc _ _ htc =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [PAS.Lx, Ast.Expr.ty]
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => hex _ hsl hs.1 }

/-- A pending store of the assignment over its value is inert, in a
memory where its object is a slot. -/
theorem inert_pendAP {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {fp : Footprint} :
    Inert L a M (.pend S.aP (.val S.w fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ S.bo S.off S.c.size S.alA →
      ∃ r' m', Red ⟨L, a⟩ (.pend S.aP (.val S.w fp)) m₁ r' m' := by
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hsl))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hsl }

theorem red_pendAP {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {e r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.pend S.aP e) M r' M') : r' = e ∧ M' = setMem M S.bo S.off S.bs := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hsl
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgLPend]⟩

/-- `I`'s variable, after the assignment's store. -/
theorem PAS.OK.incA (hS : S.OK L a m) :
    PInc ⟨L, a⟩ (setMem m S.bo S.off S.bs) S.lv S.inc S.sz S.bx S.al S.q S.q' :=
  ⟨hS.inc.var, by rw [ptrCellAt_setMem_ne hS.ne.symm]; exact hS.inc.cell, slotAt_setMem hS.inc.slot,
    by rw [addPtr_setMem]; exact hS.inc.add⟩

/-- The two stores, in either order. -/
theorem PAS.OK.stores (hS : S.OK L a m) :
    storePtrMem (setMem m S.bo S.off S.bs) S.bx 0 S.q' = setMem (S.mS m) S.bo S.off S.bs := by
  simp only [PAS.mS, storePtrMem]
  exact setMem_comm hS.ne

end

/-! ### `*I = R` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : PAS}

theorem PAF.nc {k : RExpr} {M : Mem} (h : PAF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hL hR htR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads htR hL.wat
    exact not_exprConflict_two hL.nc hR.not_exprConflict (not_kidsConflict_pair hc.2 hc.1)
  | vp hL hR htR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads htR hL.wat
    exact not_exprConflict_pend' (not_exprConflict_two hL.nc hR.not_exprConflict (not_kidsConflict_pair hc.2 hc.1))
  | done => exact not_exprConflict_val
  | pA => exact not_exprConflict_pend
  | pI => exact not_exprConflict_pend
  | pIA => exact not_exprConflict_pend' not_exprConflict_pend

variable (hS : S.OK L a m)
include hS

theorem PAF.inert {k r₀ x k' : RExpr} {M : Mem} (h : PAF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_asg (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR htR
    · exact hL.inert hS hp'
    · exact hR.inert_agree (hS.agRM hL.inM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_asg hS.slot (fun hd => hL.done_q hd) hL.not_bitField hR htR
      · exact hL.inert hp'
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hR; exact he₀.inert
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendAP (hS.slotM (.inr rfl))
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendAP hS.slot
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem PAF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : PAF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_asg (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR htR
    · exact hL.inertRet hS hp'
    · exact hR.inertRet_agree (hS.agRM hL.inM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_asg hS.slot (fun hd => hL.done_q hd) hL.not_bitField hR htR
      · exact hL.inertRet hp'
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hR; exact he₀.inert
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendAP (hS.slotM (.inr rfl))
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendAP hS.slot
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val

/-- **The steps of `*I = R`.** -/
theorem PAF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : PAF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : PAF L a m S k' M' ∧ paW S.lv S.R k' < paW S.lv S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.src hS.rhs_good) TAvoid.src, by simp [paW, pdW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kL kR M₁ hL hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
      · obtain ⟨f₁, rfl, hf₁, rfl⟩ := hL.done_q hdone.1
        obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR hdone.2
        rcases hS.red_asg (hS.slotM (.inr rfl)) rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [paW]⟩
        · exact ⟨.pA, by simp [paW]⟩
      · cases hred
        case pendLift i _ _ _ hk =>
          match i, hk with
          | 0, hk =>
            simp at hk; subst hk
            cases hL with
            | vp hv => exact ⟨by simpa using PAF.vp hv hR htR, by simp [paW, pdW]; omega⟩
            | vd hv => exact (hv.not_pend rfl).elim
          | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
        all_goals first
          | (simp_all [RExpr.done, compoundLhs]; done)
          | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
          | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
    · obtain ⟨hL', hw⟩ := hL.step hS hp' hred
      exact ⟨.node hL' hR htR, by simp [paW]; omega⟩
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hS.agRM hL.inM) hS.avR htR hp' hred
      exact ⟨.node hL hR' htR', by simp [paW]; omega⟩
  | @vp kL kR hL hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.node (.vd hL) hR htR, by simp [paW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
        · obtain ⟨f₁, rfl, hf₁⟩ := hL.done_q hdone.1
          obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR hdone.2
          rcases hS.red_asg hS.slot rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
          · exact ⟨.pI, by simp [paW]⟩
          · exact ⟨.pIA, by simp [paW]⟩
        · cases hred
          case pendLift i _ _ _ hk =>
            match i, hk with
            | 0, hk => simp at hk; subst hk; exact (hL.not_pend rfl).elim
            | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
          all_goals first
            | (simp_all [RExpr.done, compoundLhs]; done)
            | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
            | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
      · obtain ⟨rfl, hL', hw⟩ := hL.step hS hp' hred
        exact ⟨.vp hL' hR htR, by simp [paW]; omega⟩
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR htR hp' hred
        exact ⟨.vp hL hR' htR', by simp [paW]; omega⟩
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | pA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendAP (hS.slotM (.inr rfl)) hred
      exact ⟨.done, by simp [paW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.incA.red_pend hred
      rw [hS.stores]
      exact ⟨.done, by simp [paW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pIA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.pA, by simp [paW]⟩
    | pend hp' =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendAP hS.slot hred
        exact ⟨.pI, by simp [paW]⟩
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem PAF.exists {k : RExpr} {M : Mem} (h : PAF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok, -⟩ := hS.inc.slot
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kL kR M₁ hL hR htR =>
    cases hdL : kL.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hL.exists hS hdL
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hR.agree (hS.agRM hL.inM)) hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        have hin : Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) :=
          hS.inert_asg (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩) hL.not_bitField
            hR htR
        obtain ⟨r', M', hred⟩ := hin.slice
          ⟨by
            intro k hk; simp at hk
            rcases hk with rfl | rfl
            · rw [hdL]; rfl
            · rw [hdR]; rfl, by simp [NodeInSlice, Ast.Expr.ty, hS.ty.1, hS.acc]⟩
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | vp => exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd
  | pA =>
    obtain ⟨blk', hb', hok', -⟩ := hS.slotM (.inr rfl)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgLPend] using hb') hok'.2.1, rfl⟩
  | pI =>
    obtain ⟨blk', hb', hok', -⟩ := hS.incA.slot
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb') hok'.2.1, rfl⟩
  | pIA => exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {S : PAS}

/-- **`*I = R` evaluates silently** to `R`'s value `w`, with `I`'s store
made and `w`'s bytes written at the object `I`'s value points to (module
documentation). -/
theorem exec_asgPInc (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val S.w fp) ec k a stk (setMem (S.mS m) S.bo S.off S.bs))
      (.expr (.src S.A) ec k a stk m) := by
  suffices key : ∀ r M, PAF L a m S r M →
      Exec L E log (fun st => ∃ fp, st = .expr (.val S.w fp) ec k a stk (setMem (S.mS m) S.bo S.off S.bs))
        (.expr r ec k a stk M) from key _ _ .src
  intro r
  induction hw : paW S.lv S.R r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro M h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      have hstep : ∀ {l st}, Step L E log (.expr r ec k a stk M) l st →
          l = none ∧ ∃ r' M', st = .expr r' ec k a stk M' ∧ PAF L a m S r' M' ∧
            paW S.lv S.R r' < paW S.lv S.R r := by
        intro l st hs
        obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
          (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
        obtain ⟨h', hw'⟩ := h.step hS hp hred
        exact ⟨rfl, r', M', rfl, h', hw'⟩
      obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
      refine .step (step_of_red h.nc hb hp hred) (fun l st hs => (hstep hs).1) ?_
      intro st hs
      obtain ⟨-, r', M', rfl, h', hw'⟩ := hstep hs
      exact ih _ (hw ▸ hw') r' rfl M' h'

variable {Q : State → Prop}

/-- **The statement `*I = R;`** (`*--es_ = 0;`). -/
theorem exec_asgPIncStmt {k : Cont} {stk : List Frame} (hS : S.OK L a m)
    (h : Exec L E log Q (.stmt .null k a stk (setMem (S.mS m) S.bo S.off S.bs))) :
    Exec L E log Q (.stmt (.expr S.A) k a stk m) :=
  only_exprS.exec <| (exec_asgPInc hS notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

end

end VerifiedCC.Logic
