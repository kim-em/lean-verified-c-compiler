/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachEngines
import TrackerTheorems.VCG.FrameStore

/-!
# `(lv = e) op R`, `R` a pure operand

nauty's `if ((x = workset0 & g[lab[i]]) != 0)` (naugraph.c:422) and
`if ((orbits[i] = orbits[orbits[i]]) == i)` (nautil.c:284) compare an
assignment with a pure operand. This file covers `A op R` for `A` an
integer assignment `lv = e` meeting `AsgOK`, the comparison's left
operand the bare `.assign` node, and any pure `R` whose reads avoid the
block `A` writes (`LoadsAvoid`) and whose values agree before and after
the store (`ValsAgree`), after `IncCmpV.lean`'s method. The assignment's
node either makes its store at once (`Red.assign`) or defers it
(`Red.defer`), the pending store then lifted past the comparison's node
(`Red.pendLift`). `R` may step before the store, while it is pending (in
the memory before it), and after it, resuming where it was once the
store is made.

Not covered: a comparison whose left operand is the assignment under a
conversion (the usual arithmetic conversions of C17 6.5.8p3, 6.5.9p4,
as in `int x; (x = -1) < 1u`, where the value compared is not the value
stored). Both nauty sites compare the bare assignment.

`AsgOK` is what the engine asks of `A`; `Asg.asgOK` gives it for `Asg`
(`VerifiedCCLogic/Assign.lean`: `lv` a non-volatile integer variable whose
object is a cell, `e` pure of value `v`) and `AsgL.asgOK` for `AsgL`
(`VerifiedCCLogic/AssignLv.lean`: `lv` an integer lvalue `locVal`
locates, as `*p` or `p[i]`, whose bytes are a slot). The value of the
assignment is `v`, the value they give it (the frontend's right operand,
converted to the left operand's type, C17 6.5.16p3, 6.5.16.1p2).

The forms (`AF`): the source; the node over `A`'s forms (`AFv`, before
its store) and `R`'s; the node with `A`'s value, the store made (`vd`);
the node under `A`'s pending store (`lift`); the comparison's value under
the store (`pval`); the value, the store made (`done`). Every execution
reaches the comparison of `v` with `R`'s value, the store made
(`reach_cmpAsgV`); `reach_iteAsgV` is the `if` over it, and the frame
rules `reach_vcg_iteAsg` (an integer slot) and `reach_vcg_iteAsgLt` (an
lvalue into a block below the caller's `next`) are its uses.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The syntax and numbers of `A op R`: `A` is `.assign lhs rhs`, of value
`v`, writing into block `bx`, its deferred store `aP`, and `mA` the memory
after its store; `y` is `R`'s value. -/
structure ACmp where
  lhs : Ast.Expr
  rhs : Ast.Expr
  tyA : QualType
  catA : ValueCat
  locA : SrcPos
  o : CmpOp
  kc : CmpKind
  R : Ast.Expr
  fe' : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  bx : BlockId
  aP : PendStore
  mA : Mem
  v : Int
  y : Int

namespace ACmp
variable (S : ACmp)

/-- `A`. -/
abbrev A : Ast.Expr := .mk (.assign S.lhs S.rhs) S.tyA S.catA S.locA
/-- `A op R`. -/
abbrev E : Ast.Expr := .mk (.cmp S.o S.kc S.A S.R S.fe') S.ty S.cat S.loc
/-- The comparison's value. -/
abbrev z : Int := cmpRes S.o S.v S.y

end ACmp

/-- **What the engine asks of the assignment `A`**, in the memory `m`
before its store: its operands' sources are `Good`; its node, once both
operands are evaluated, is inert and steps, and every step makes the
store (to `mA`) or defers it (`aP`), with a footprint writing only `bx`;
the outer `.pend` redex over any expression is inert (`ipend`), has a
firing step (`xpend`), and every step of it fires the store (`rpend`). `Asg.asgOK` (an integer variable) and `AsgL.asgOK` (an
lvalue `locVal` locates, as `*p` or `a[i]`) give it. -/
structure AsgOK (L : Linked) (a : Act) (m : Mem) (S : ACmp) : Prop where
  gl : Good ⟨L, a⟩ m S.lhs
  gr : Good ⟨L, a⟩ m S.rhs
  inode : ∀ {kl kr}, PE ⟨L, a⟩ m S.lhs kl → PE ⟨L, a⟩ m S.rhs kr →
    Inert L a m (.op (.assign S.lhs S.rhs) S.tyA [kl, kr])
  rnode : ∀ {kl kr r' m'}, PE ⟨L, a⟩ m S.lhs kl → PE ⟨L, a⟩ m S.rhs kr →
    Red ⟨L, a⟩ (.op (.assign S.lhs S.rhs) S.tyA [kl, kr]) m r' m' →
    (∃ fp, WAt S.bx fp ∧ r' = .val (.int S.v) fp ∧ m' = S.mA) ∨
      (∃ fp, WAt S.bx fp ∧ r' = .pend S.aP (.val (.int S.v) fp) ∧ m' = m)
  xnode : ∀ {kl kr}, PE ⟨L, a⟩ m S.lhs kl → PE ⟨L, a⟩ m S.rhs kr → kl.done.isSome → kr.done.isSome →
    ∃ r' m', Red ⟨L, a⟩ (.op (.assign S.lhs S.rhs) S.tyA [kl, kr]) m r' m'
  ipend : ∀ e, Inert L a m (.pend S.aP e)
  rpend : ∀ {e r' m'}, Red ⟨L, a⟩ (.pend S.aP e) m r' m' → r' = e ∧ m' = S.mA
  xpend : ∀ e, ∃ r' m', Red ⟨L, a⟩ (.pend S.aP e) m r' m'
  kept : ∀ K : BlockId → Prop, ¬ K S.bx → Kept K m S.mA

/-- **The premises of `A op R`** (module documentation). -/
structure ACmp.OK (L : Linked) (a : Act) (m : Mem) (S : ACmp) : Prop where
  asg : AsgOK L a m S
  kc : cmpIsInt S.kc
  rv : pureVal ⟨L, a⟩ m S.R = some S.y
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (S.mA) m e₀
  avR : LoadsAvoid ⟨L, a⟩ m S.bx S.R

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : ACmp)

/-- The forms of `A`, before its store. -/
inductive AFv : RExpr → Prop
  | src : AFv (.src S.A)
  | node {kl kr} : PE ⟨L, a⟩ m S.lhs kl → PE ⟨L, a⟩ m S.rhs kr → AFv (.op (.assign S.lhs S.rhs) S.tyA [kl, kr])
  | pend {fp} : WAt S.bx fp → AFv (.pend S.aP (.val (.int S.v) fp))

/-- The forms of `A op R`, in the memory before `A`'s store or after it. -/
inductive AF : RExpr → Mem → Prop
  | src : AF (.src S.E) m
  | node {kA kR} : AFv L a m S kA → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AF (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [kA, kR]) m
  | vd {fp kR} : WAt S.bx fp → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AF (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR]) (S.mA)
  | lift {fp kR} : WAt S.bx fp → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AF (.pend S.aP (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR])) m
  | pval {fp} : AF (.pend S.aP (.val (.int S.z) fp)) m
  | done {fp} : AF (.val (.int S.z) fp) (S.mA)

end

/-- The work left. -/
def afW (lhs rhs R : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (ew lhs + ew rhs + 3) + ew R + 6
  | .op _ _ [kA, kR] => 2 * asgW lhs rhs kA + W kR + 3
  | .pend _ (.op _ _ [_, kR]) => W kR + 4
  | .pend _ _ => 1
  | _ => 0

/-! ### `A` -/

/-- **The steps of the assignment's node**, with the footprint of its
value writing only the cell's block. -/
theorem Asg.red_node_wat {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : Asg X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl) (hr : PE X m rhs kr)
    {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, WAt b fp ∧ r' = .val (.int v) fp ∧ m' = storeMem m b n v) ∨
      (∃ fp, WAt b fp ∧ r' = .pend (asgPend b n v) (.val (.int v) fp) ∧ m' = m) := by
  have hwp : ∀ st w fp, r' = .pend st (.val w fp) → WAt b fp := by
    intro st w fp he
    subst he
    generalize hr' : RExpr.pend st (.val w fp) = r'' at hred
    cases hred
    all_goals first | (cases hr'; done) | skip
    case defer =>
      simp only [RExpr.pend.injEq, RExpr.val.injEq] at hr'
      obtain ⟨-, -, rfl⟩ := hr'
      obtain ⟨-, -, hlast, hrd⟩ := h.red_val hl hr ‹Red _ _ _ (.val _ _) _›
      exact wat_of_last hlast rfl hrd
    all_goals exact absurd ‹_› (fun hk => getElem_pair_pend hl hr hk)
  rcases h.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
  · obtain ⟨-, -, hlast, hrd⟩ := h.red_val hl hr hred
    exact .inl ⟨fp, wat_of_last hlast rfl hrd, rfl, rfl⟩
  · exact .inr ⟨fp, hwp _ _ _ rfl, rfl, rfl⟩

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

/-- The outer `.pend` redex of the assignment's pending store over any
expression is inert (`Asg.inert_pend`, for the store lifted over the
comparison); steps inside the expression are not its concern. -/
theorem Asg.inert_pendE (h : Asg ⟨L, a⟩ m lhs rhs b n s al v) {e : RExpr} :
    Inert L a m (.pend (asgPend b n v) e) := by
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgPend b n v) e) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [asgPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm h.cell))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.cell }

/-- A step of the assignment's pending store over any expression is its
firing: the expression, the store made (`Asg.red_pend`, for the store
lifted over the comparison; `xpend` gives the step). -/
theorem Asg.red_pendE (h : Asg ⟨L, a⟩ m lhs rhs b n s al v) {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgPend b n v) e) m r' m') : r' = e ∧ m' = storeMem m b n v := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := h.cell
    simp only [asgPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', asgPend]⟩

end

/-- **The steps of an lvalue assignment's node**, with the footprint of
its value writing only the slot's block. -/
theorem AsgL.red_node_wat {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk} {al : Nat} {w : Val}
    {bs : List AByte} (h : AsgL X m lhs rhs b off c al w bs) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, WAt b fp ∧ r' = .val w fp ∧ m' = setMem m b off bs) ∨
      (∃ fp, WAt b fp ∧ r' = .pend (asgLPend b off bs) (.val w fp) ∧ m' = m) := by
  have hwp : ∀ st w' fp, r' = .pend st (.val w' fp) → WAt b fp := by
    intro st w' fp he
    subst he
    generalize hr' : RExpr.pend st (.val w' fp) = r'' at hred
    cases hred
    all_goals first | (cases hr'; done) | skip
    case defer =>
      simp only [RExpr.pend.injEq, RExpr.val.injEq] at hr'
      obtain ⟨-, -, rfl⟩ := hr'
      obtain ⟨-, -, hlast, hrd⟩ := h.red_val hl hr ‹Red _ _ _ (.val _ _) _›
      exact wat_of_last hlast rfl hrd
    all_goals exact absurd ‹_› (fun hk => getElem_pair_pend hl hr hk)
  rcases h.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
  · obtain ⟨-, -, hlast, hrd⟩ := h.red_val hl hr hred
    exact .inl ⟨fp, wat_of_last hlast rfl hrd, rfl, rfl⟩
  · exact .inr ⟨fp, hwp _ _ _ rfl, rfl, rfl⟩

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk} {al : Nat} {w : Val}
  {bs : List AByte}

/-- The outer `.pend` redex of an lvalue assignment's pending store over
any expression is inert; steps inside the expression are not its
concern. -/
theorem AsgL.inert_pendE (h : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {e : RExpr} :
    Inert L a m (.pend (asgLPend b off bs) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b off c.size al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b off bs) e) m₁ r' m' := by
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

/-- A step of an lvalue assignment's pending store over any expression is
its firing: the expression, the store made (`xpend` gives the step). -/
theorem AsgL.red_pendE (h : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b off bs) e) m r' m') : r' = e ∧ m' = setMem m b off bs := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgLPend]⟩

end

/-! ### The two assignments -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {tyA : QualType} {catA : ValueCat} {locA : SrcPos}
  {o : CmpOp} {kc : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {y : Int}

/-- **An assignment to an integer variable** (`Asg`) meets `AsgOK`. -/
theorem Asg.asgOK {b n : Nat} {s : Bool} {al : Nat} {v : Int} (h : Asg ⟨L, a⟩ m lhs rhs b n s al v) :
    AsgOK L a m ⟨lhs, rhs, tyA, catA, locA, o, kc, R, fe', ty, cat, loc, b, asgPend b n v, storeMem m b n v, v, y⟩ where
  gl := by obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var; exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
  gr := .inl (by simp [h.val])
  inode hl hr := h.inert_node hl hr
  rnode hl hr hred := Asg.red_node_wat h hl hr hred
  xnode hl hr hdl hdr := h.red_exists hl hr hdl hdr h.cell
  ipend _ := Asg.inert_pendE h
  rpend hred := Asg.red_pendE h hred
  xpend _ := by
    obtain ⟨blk, hb, hok⟩ := h.cell
    exact ⟨_, _, .pendFire (by simpa [asgPend] using hb) hok.2.1⟩
  kept _ hK := Kept.storeMem hK _ _

/-- **An assignment of an integer through an lvalue** (`AsgL`: `*p`,
`a[i]`, `p[i]`) meets `AsgOK`. -/
theorem AsgL.asgOK {b off : Nat} {c : Chunk} {al : Nat} {v : Int} {bs : List AByte}
    (h : AsgL ⟨L, a⟩ m lhs rhs b off c al (.int v) bs) :
    AsgOK L a m ⟨lhs, rhs, tyA, catA, locA, o, kc, R, fe', ty, cat, loc, b, asgLPend b off bs, setMem m b off bs,
      v, y⟩ where
  gl := good_of_locVal h.loc
  gr := h.rhs_good
  inode hl hr := h.inert_node hl hr
  rnode hl hr hred := AsgL.red_node_wat h hl hr hred
  xnode hl hr hdl hdr := h.red_exists hl hr hdl hdr h.slot
  ipend _ := AsgL.inert_pendE h
  rpend hred := AsgL.red_pendE h hred
  xpend _ := by
    obtain ⟨blk, hb, hok, -⟩ := h.slot
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
  kept _ hK := Kept.setMem hK _ _

end

section
variable {L : Linked} {a : Act} {m : Mem} {S : ACmp}

theorem AFv.not_done {k : RExpr} (h : AFv L a m S k) : k.done = none := by cases h <;> rfl

theorem AFv.wat {k : RExpr} (h : AFv L a m S k) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hl hr =>
    simpa [RExpr.touched, touchedList] using
      wat_append (bx := S.bx) (wat_reads hl.reads) (wat_append (wat_reads hr.reads) wat_nil)
  | pend hf => simpa [RExpr.touched] using hf

theorem AFv.nc {k : RExpr} (h : AFv L a m S k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hl hr => exact not_exprConflict_node hl hr
  | pend => exact not_exprConflict_pend

variable (hS : S.OK L a m)
include hS

theorem AFv.inert {k r₀ x k' : RExpr} (h : AFv L a m S k) (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl hr =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.asg.inode hl hr
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hS.asg.ipend _
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem AFv.inertRet {k r₀ x k' : RExpr} (h : AFv L a m S k) (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl hr =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.asg.inode hl hr
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hS.asg.ipend _
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

theorem AFv.step {k r₀ x k' : RExpr} {m' : Mem} (h : AFv L a m S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') :
    (m' = m ∧ AFv L a m S k' ∧ asgW S.lhs S.rhs k' < asgW S.lhs S.rhs k) ∨
      (∃ fp, k' = .val (.int S.v) fp ∧ WAt S.bx fp ∧ m' = S.mA) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact .inl ⟨rfl, .node (.src hS.asg.gl) (.src hS.asg.gr), by simp [asgW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kl kr hl hr =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases hS.asg.rnode hl hr hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact .inr ⟨fp, rfl, hf, rfl⟩
      · exact .inl ⟨rfl, .pend hf, by simp [asgW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact .inl ⟨rfl, .node (back hx) hr, by simp [asgW, Wl]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact .inl ⟨rfl, .node hl (back hx), by simp [asgW, Wl]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.asg.rpend hred
      exact .inr ⟨fp, rfl, hf, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem AFv.exists {k : RExpr} (h : AFv L a m S k) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kl kr hl hr =>
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨r', m'', hred⟩ := hS.asg.xnode hl hr (by simp [hdl]) (by simp [hdr])
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => obtain ⟨r', m', hr⟩ := hS.asg.xpend (.val (.int S.v) _); exact ⟨_, _, _, _, .here, hr, rfl⟩

end

/-! ### Steps -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : ACmp} (hS : S.OK L a m)
include hS

theorem ACmp.OK.agM {M : Mem} (hM : M = m ∨ M = S.mA) : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀ := by
  rcases hM with rfl | rfl
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agR

/-- The value of `R`, once done. -/
theorem ACmp.OK.r_done {kR : RExpr} (hR : PE ⟨L, a⟩ m S.R kR) {fp : Footprint} (hd : kR.done = some fp) :
    kR = .val (.int S.y) fp ∧ Reads fp := by
  obtain ⟨v, f, hv, hf, rfl⟩ := hR.done_val (by simp [hd]) (by simp [hS.rv])
  rw [hS.rv] at hv; cases hv
  simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

omit hS in
theorem nc_pairA {fp : Footprint} {kR : RExpr} (hf : WAt S.bx fp) (hR : PE ⟨L, a⟩ m S.R kR)
    (ha : TAvoid S.bx kR) : ¬ KidsConflict (unseqKids (.cmp S.o S.kc S.A S.R S.fe')
      [.val (.int S.v) fp, kR]) := by
  obtain ⟨h₁, h₂⟩ := hR.not_conflict ha (g := fp) hf
  exact not_kidsConflict_pair h₂ h₁

theorem ACmp.OK.inert_vd {M : Mem} {fp : Footprint} {kR : RExpr} (hf : WAt S.bx fp) (hR : PE ⟨L, a⟩ m S.R kR)
    (ha : TAvoid S.bx kR) :
    Inert L a M (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR]) :=
  inert_cmpV hS.kc fun f₁ f₂ hd₁ hd₂ => by
    simp [RExpr.done] at hd₁; subst hd₁
    obtain ⟨h₁, h₂⟩ := hR.not_conflict ha hf
    obtain ⟨rfl, hf₂⟩ := hS.r_done hR hd₂
    exact ⟨_, _, rfl, rfl, noConflict_pair h₂ h₁⟩

theorem ACmp.OK.inert_node {M : Mem} {kA kR : RExpr} (hA : AFv L a m S kA) :
    Inert L a M (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [kA, kR]) :=
  inert_cmpV hS.kc fun f₁ f₂ hd₁ _ => by rw [hA.not_done] at hd₁; cases hd₁

omit hS in
theorem AF.nc {k : RExpr} {M : Mem} (h : AF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hA hR ha =>
    refine not_exprConflict_two hA.nc (hR.not_exprConflict) ?_
    obtain ⟨h₁, h₂⟩ := hR.not_conflict ha hA.wat
    exact not_kidsConflict_pair h₂ h₁
  | vd hf hR ha =>
    exact not_exprConflict_two (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1) hR.not_exprConflict
      (nc_pairA hf hR ha)
  | lift hf hR ha =>
    exact not_exprConflict_pend' (not_exprConflict_two (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1)
      hR.not_exprConflict (nc_pairA hf hR ha))
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

omit hS in
theorem AF.inM {k : RExpr} {M : Mem} (h : AF L a m S k M) : M = m ∨ M = S.mA := by
  cases h <;> simp

theorem AF.inert {k r₀ x k' : RExpr} {M : Mem} (h : AF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  have hag := hS.agM h.inM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hA hR ha =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_node hA
    · exact hA.inert hS hp'
    · exact hR.inert_agree hag hp'
  | vd hf hR ha =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_vd hf hR ha
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    · exact hR.inert_agree hag hp'
  | lift hf hR ha =>
    cases hp with
    | here => exact hS.asg.ipend _
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_vd hf hR ha
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
      · exact hR.inert_agree hag hp'
  | pval =>
    cases hp with
    | here => exact hS.asg.ipend _
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem AF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : AF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  have hag := hS.agM h.inM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hA hR ha =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_node hA
    · exact hA.inertRet hS hp'
    · exact hR.inertRet_agree hag hp'
  | vd hf hR ha =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_vd hf hR ha
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    · exact hR.inertRet_agree hag hp'
  | lift hf hR ha =>
    cases hp with
    | here => exact hS.asg.ipend _
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_vd hf hR ha
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
      · exact hR.inertRet_agree hag hp'
  | pval =>
    cases hp with
    | here => exact hS.asg.ipend _
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem ACmp.OK.good : Good ⟨L, a⟩ m S.R := .inl (by simp [hS.rv])

theorem AF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : AF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : AF L a m S k' M' ∧ afW S.lhs S.rhs S.R k' < afW S.lhs S.rhs S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.src hS.good) TAvoid.src, by simp [afW, asgW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kA kR hA hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · obtain ⟨st, e', rfl, rfl, rfl⟩ := red_cmpNode hS.kc hA.not_done
        (fun _ _ he => by subst he; exact hR.not_pend) hred
      cases hA with
      | pend hf => exact ⟨.lift hf hR htR, by simp [afW, asgW]; omega⟩
    · rcases hA.step hS hp' hred with ⟨rfl, hA', hw⟩ | ⟨fp, rfl, hf, rfl⟩
      · exact ⟨.node hA' hR htR, by simp [afW]; omega⟩
      · refine ⟨.vd hf hR htR, ?_⟩
        cases hA <;> simp [afW, asgW, Wl] <;> omega
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR htR hp' hred
      exact ⟨.node hA hR' htR', by simp [afW]; omega⟩
  | @vd fp kR hf hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
      obtain ⟨he, -⟩ := hS.r_done hR rfl
      cases he
      exact ⟨.done, by simp [afW]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree hS.agR hS.avR htR hp' hred
      exact ⟨.vd hf hR' htR', by simp [afW]; omega⟩
  | @lift fp kR hf hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.asg.rpend hred
      exact ⟨.vd hf hR htR, by simp [afW, asgW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
        obtain ⟨he, -⟩ := hS.r_done hR rfl
        cases he
        exact ⟨.pval, by simp [afW]⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR htR hp' hred
        exact ⟨.lift hf hR' htR', by simp [afW]; omega⟩
  | pval =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.asg.rpend hred
      exact ⟨.done, by simp [afW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem AF.exists {k : RExpr} {M : Mem} (h : AF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | node hA hR htR =>
    obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hA.exists hS
    exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
  | @vd fp kR hf hR htR =>
    have hR' := hR.agree hS.agR
    cases hdR : kR.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hR' hdR
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
    | some f =>
      obtain ⟨rfl, -⟩ := hS.r_done hR hdR
      obtain ⟨h₁, h₂⟩ := hR.not_conflict htR hf
      exact ⟨_, _, _, _, .here, .cmpInt hS.kc (noConflict_pair h₂ h₁), rfl⟩
  | lift => obtain ⟨r', m', hr⟩ := hS.asg.xpend _; exact ⟨_, _, _, _, .here, hr, rfl⟩
  | pval => obtain ⟨r', m', hr⟩ := hS.asg.xpend _; exact ⟨_, _, _, _, .here, hr, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : ACmp}

/-- **`A op R` evaluates silently** to the comparison of `A`'s value with
`R`'s, `A`'s store made, into a block not protected. -/
theorem reach_cmpAsgV (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K S.bx) (hI : I (.expr (.src S.E) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int S.z) fp) ec k a stk (S.mA), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int S.z) fp) ec k a stk (S.mA), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.E) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.E) ec k a stk m) rfl (AF L a m S) (afW S.lhs S.rhs S.R)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r M h
    rcases h.inM with rfl | rfl
    · exact Kept.refl _
    · exact hS.asg.kept K hK
  · intro r M h hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r M h hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', M', rfl, h', hw'⟩
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **`if (A op R) t else e`**, `A`'s store into a block not protected. -/
theorem reach_iteAsgV (hIK : IKeep I K) (hS : S.OK L a m) {t e : Stmt} {k : Cont} {stk : List Frame}
    (hK : ¬ K S.bx) (hI : I (.stmt (.ite S.E t e) k a stk m, log))
    (hk : I (.stmt (if S.z ≠ 0 then t else e) k a stk (S.mA), log) →
      Reach (openLTS L E) I W Q (.stmt (if S.z ≠ 0 then t else e) k a stk (S.mA), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite S.E t e) k a stk m, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpAsgV hIK hS notAsm_ite hK hI₀ fun _ hI₁ => Only.reachSame hIK only_iteV rfl rfl hI₁ hk

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if ((x = e) op R) tb else eb`**, the comparison's left operand the
bare assignment (no conversion around it), for an integer slot `x`, `e` pure
of value `v` and `R` pure of value `y`, its reads avoiding `x`: the
branch the comparison of `v` with `y` picks, in a memory with `x`
updated (to `v` wrapped to its cell; `v` itself for the frontend's
converted right operand). -/
theorem reach_vcg_iteAsg (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M rhs = some v)
    {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n v) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n v = v') {tS eS : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) tyA catA locA)
      R fe') ty cat loc) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' →
      I (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs)
      tyA catA locA) R fe') ty cat loc) tS eS) k A stk M, log) := by
  let J : ACmp := ⟨.mk (.var (.local x)) t .lvalue l, rhs, tyA, catA, locA, o, kcm, R, fe', ty, cat, loc,
    s.b, asgPend s.b n v, storeMem M s.b n v, v, y⟩
  have hS : J.OK L A M := { asg := Asg.asgOK (hF.asg hl hlay hlo hv), kc := hkc, rv := hR, agR := hag, avR := hav }
  exact reach_iteAsgV (S := J) hIK hS (hF.notK hK hl) hI (h _ (hw ▸ hF.store hl hlay v))

/-- **`if ((lv = e) op R) tb else eb`**, the comparison's left operand the
bare assignment (no conversion around it), for an integer lvalue `lv`
designating a slot of a block below the caller's `next` (nautil.c:284's
`if ((orbits[i] = orbits[orbits[i]]) == i)`, `orbits` the caller's
array; `AsgL`), the block unshared and not protected, and `R` pure, its
reads avoiding the block: the branch the comparison of `v` with `R`'s
value `y` picks, the frame holding after the write, made on both sides. -/
theorem reach_vcg_iteAsgLt (hIK : IKeep I K) (hF : Fr L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat}
    {c : Chunk} {al : Nat} {v : Int} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off c al (.int v) bs)
    (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off bs) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M b R) {tS eS : Stmt} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M,
      log))
    (h : ∀ M', Fr L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M, log) := by
  let J : ACmp := ⟨lhs, rhs, tyA, catA, locA, o, kcm, R, fe', ty, cat, loc, b, asgLPend b off bs,
    VerifiedCC.Logic.setMem M b off bs, v, y⟩
  have hS : J.OK L A M := { asg := AsgL.asgOK ha, kc := hkc, rv := hR, agR := hag, avR := hav }
  exact reach_iteAsgV (S := J) hIK hS hKb hI
    (h _ (hF.setMem_lt hb hsh off bs (ha.ambJoin hF.base.ok)) (by simpa using hK))

end

end VerifiedCC.Logic.VCG
