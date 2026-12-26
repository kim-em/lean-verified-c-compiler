/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsEvalOrder
import VerifiedCC.C.SemTestsBitFoot
import VerifiedCC.C.SemTestsSmallGapsFrontend
import VerifiedCC.C.SemTestsMainArgv

/-!
# A deferred-order conflict, step by step

docs/C-SEMANTICS.md, *Deferred stores and early reads*: with
`union w { int i; char b[4]; } g;` (`g.i` zero) and `int a[4];` (zeros),
`a[g.b[g.i++]]++ + a[0]` is undefined (C17 6.5p2) in the order that
reads `g.b[0]` before the store of `g.i++`: `g.b[0]` reads 0, so the
increment is of `a[0]`, unsequenced with the read of `a[0]`.

`SemTestsEvalOrder` checks the pieces (`order_postfix_old`,
`pend_lift_path`, `order_postfix_member_ub`,
`order_postfix_member_conflict_ub`). Here they compose, as steps of the
full expression (`deferred_order_wrong`), from the expression the
frontend gives (`fullE`, `frontend_deferred_shape`), in the unit's startup
memory (`m0`, `m0_init`). Every step but the last is a `Step.exprStep`,
with no conflict yet (`nc_of`); the last is a `Step.exprConflictUB`:

* the nodes are started and `g` and `a` designate their blocks
  (`Red.unfold`, `Red.globalVar`; `unfold_to_e0`);
* `g.i` and `g.b` designate `g` (`Red.member`) and `g.b` decays
  (`Red.arrayDecay`); `g.i++` reads 0 and leaves its store pending
  (`Red.defer`);
* the store is lifted out of `g.b + _`, `*_` and the load
  (`Red.pendLift`), each stepping under it (`Plug.pend`: `Red.ptrAdd`,
  `Red.deref`), and `g.b[0]` reads 0 with the store still pending
  (`Red.load`, `deferred_read_old`);
* the store is made (`Red.pendFire`), the `char` is promoted
  (`Red.conv`), and `a[0]++` reads 0 and stores 1 (`Red.arrayDecay`,
  `Red.ptrAdd`, `Red.deref`, `Red.incDec`);
* `a[0]` is read (`Red.arrayDecay`, `Red.intConst`, `Red.ptrAdd`,
  `Red.deref`, `Red.load`): the operands of the `+` have made unsequenced
  accesses to `a[0]`, one a write, and the execution is undefined there
  (`Step.exprConflictUB`, `e0_wrong`).
-/

namespace VerifiedCC.C.SemTestsEvalOrderSteps

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy)
open VerifiedCC.C.SemTestsStructs (ex charTy ptComp)
open VerifiedCC.C.SemTestsCharMember (rv ptrTo)
open VerifiedCC.C.SemTestsCompoundCall (aligned_of noConflict_nil_left)
open VerifiedCC.C.SemTestsEvalOrder (rI wI rB decode_ints)

/-! ### No conflict, decided -/

/-- No two of `kids` have made conflicting accesses, either way round. -/
def pairsOk : List RExpr → Bool
  | [] => true
  | k :: ks => ks.all (fun k' => !decide (Conflict k.touched k'.touched) && !decide (Conflict k'.touched k.touched)) &&
      pairsOk ks

mutual
/-- No node of `e` has two operands that have made conflicting accesses. -/
def ncB : RExpr → Bool
  | .op _ _ kids => pairsOk kids && ncL kids
  | .seqd _ _ _ r => ncB r
  | .pend _ e => ncB e
  | _ => true

/-- `ncB` of every element. -/
def ncL : List RExpr → Bool
  | [] => true
  | k :: ks => ncB k && ncL ks
end

theorem pairsOk_kids {kids : List RExpr} (h : pairsOk kids = true) : ¬ KidsConflict kids := by
  rintro ⟨i, j, ki, kj, hij, hi, hj, hc⟩
  induction kids generalizing i j with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [pairsOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    match i, j, hi, hj with
    | 0, 0, _, _ => exact hij rfl
    | 0, j + 1, hi, hj =>
      cases hi; exact (h.1 kj (List.mem_of_getElem? hj)).1 hc
    | i + 1, 0, hi, hj =>
      cases hj; exact (h.1 ki (List.mem_of_getElem? hi)).2 hc
    | i + 1, j + 1, hi, hj => exact ih h.2 i j (fun e => hij (by omega)) hi hj

theorem ncL_get {kids : List RExpr} {i : Nat} {k : RExpr} (h : ncL kids = true) (hk : kids[i]? = some k) :
    ncB k = true := by
  induction kids generalizing i with
  | nil => simp at hk
  | cons k' ks ih =>
    simp only [ncL, Bool.and_eq_true] at h
    match i, hk with
    | 0, hk => cases hk; exact h.1
    | i + 1, hk => exact ih h.2 hk

/-- **The decision** of `¬ ExprConflict` used at each step: `ncB`. -/
theorem nc_of {e : RExpr} (h : ncB e = true) : ¬ ExprConflict e := by
  rintro ⟨n, ty, kids, r', e', hp, hk⟩
  generalize hx : RExpr.op n ty kids = x at hp
  induction hp with
  | here => subst hx; simp only [ncB, Bool.and_eq_true] at h; exact pairsOk_kids h.1 hk.of_unseq
  | kid hi _ ih => simp only [ncB, Bool.and_eq_true] at h; exact ih (ncL_get h.2 hi) hx
  | seqd _ ih => exact ih h hx
  | pend _ ih => exact ih h hx

/-! ### The program: `g`, `a` and the expression -/

/-- `union w { int i; char b[4]; }`, the frontend's composite 1
(`frontend_deferred_shape`; its composite 0 is `__va_list_tag`, which
`ptComp` stands in for, unused). -/
def wComp : Composite :=
  { tag := some "w", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "b", type := .mk (.array charTy (.fixed 4)) {} none, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def wTy : QualType := .mk (.composite 1) {} none
def aTy : QualType := .mk (.array intTy (.fixed 4)) {} none

/-- A tentative definition with external linkage. -/
def gvar (n : String) (ty : QualType) (al : Nat) : GlobalVar :=
  { name := n, symbol := n, type := ty, linkage := .external, status := .tentative, threadLocal := false,
    align := al, loc := default }

/-- The unit: `wComp`, and `g` and `a`, tentative definitions with
external linkage, as the frontend gives them. -/
def PW : Program where
  target := "x86_64-linux"
  composites := #[ptComp, wComp]
  enums := #[]
  strings := #[]
  globals := #[gvar "g" wTy 4, gvar "a" aTy 16]
  functions := #[]

def LW : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [PW] }
def aW : Act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none }

/-- A startup block of the unit's: `n` zero bytes (a tentative
definition, C17 6.9.2p2, 6.7.9p10), shared, exposed and at its load
address `addr`, as an external object is (`InitMem`). -/
def zeroBlk (n al addr : Nat) (ty : DeclTy) : Block :=
  { size := n, align := al, contents := fun i => (List.replicate n (.int 0 : AByte)).getD i .undef, alive := true,
    addr := some addr, exposed := true, born := 0, died := none, shared := true, kind := .object true,
    owner := .unit, ty := ty }

/-- `g` (block 0, `g.i` zero) and `a` (block 1, zeros). -/
def gBlk : Block := zeroBlk 4 4 4096 (LW.declTy 0 wTy)
def aBlk : Block := zeroBlk 16 16 8192 (LW.declTy 0 aTy)
def m0₀ : Mem :=
  { blocks := fun b => if b = 0 then some gBlk else if b = 1 then some aBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `m0₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def m0 : Mem := { m0₀ with handoffViews := [m0₀.sharedView] }

/-- **`m0` is a startup memory of the unit** (`InitMem`): `g` and `a`
zero-initialised, shared, exposed and at their load addresses. -/
theorem m0_init : InitMem LW m0 := by
  have hs : LW.syms = [⟨none, "g"⟩, ⟨none, "a"⟩] := by decide
  have hst : LW.strs = [] := by decide
  have hg : SemTestsMainArgv.Grid m0 := by
    intro b blk hb
    rcases b with _ | _ | b <;> simp [m0, m0₀, gBlk, aBlk, zeroBlk] at hb <;> subst hb <;> simp
  refine ⟨by rw [hs, hst]; decide, rfl, ?_, fun i x h => by simp [hst] at h, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, ⟨_, SemTestsMainArgv.consistent_grid _ hg rfl⟩, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_,
    fun b blk h => by
      rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> exact (Linked.loaderDataOf_nil rfl _).symm,
    rfl, rfl, fun b blk h ho _ => by
      rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> simp [gBlk, aBlk, zeroBlk, Block.isObject] at ho,
    fun b blk h => by rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> rfl⟩
  · intro b s h
    rw [hs] at h
    rcases b with _ | _ | b
    · cases h
      exact ⟨gBlk, rfl, .objUnit rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl⟩
    · cases h
      exact ⟨aBlk, rfl, .objUnit rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl, rfl, rfl, rfl⟩
    · simp at h
  · intro b h1 h2; rw [hs, hst] at h1; rcases b with _ | _ | b <;> simp [m0, m0₀] at h1 h2 <;> omega
  · intro b h; rcases b with _ | _ | b <;> simp [m0, m0₀] at h ⊢
  · intro b blk h; rcases b with _ | _ | b <;> simp [m0, m0₀, gBlk, aBlk, zeroBlk] at h <;> subst h <;> intro h <;> cases h
  · intro b blk h
    rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> simp only [gBlk, aBlk, zeroBlk, true_iff]
    · exact .sym (s := ⟨none, "g"⟩) (by rw [hs]; rfl) rfl (Linked.loaderDataOf_nil rfl _)
    · exact .sym (s := ⟨none, "a"⟩) (by rw [hs]; rfl) rfl (Linked.loaderDataOf_nil rfl _)
  · intro b blk h; rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> rfl
  · intro b blk h; rcases b with _ | _ | b <;> simp [m0, m0₀] at h <;> subst h <;> rfl

/-- `m0` with `g`'s block marked as a returned call out's result buffer
(`Block.envNoWrite`), which no startup block is. -/
def m0M : Mem := { m0 with blocks := fun b => if b = 0 then some { gBlk with envNoWrite := true } else m0.blocks b }

/-- **No startup memory marks a block** (`InitMem.noEnvMark`; Quake Q5 PR
C2, F2, round 4): `m0M`, which differs from the startup memory `m0`
(`m0_init`) only in the mark on `g`'s block, is not a startup memory, so
the theorems' startup premise does not include it. -/
theorem m0M_not_init : ¬ InitMem LW m0M := fun h => by
  have := h.noEnvMark 0 _ rfl
  cases this

/-- **In the startup memory the environment may write `g`**
(`Mem.EnvOps.write`, `Block.EnvWritable`): a store of the foreign code to
an object of static storage duration (C17 6.2.4p3, 6.5.16p3). -/
theorem m0_env_write_g (A : Nat → Prop) :
    ∃ m', m0.EnvOps A [.write 4096 1] m' :=
  ⟨_, .write (b := 0) (blk := gBlk) (base := 4096) ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
    (by env_writable) .nil⟩

def gV : Ast.Expr := ex (.var (.global "g")) wTy
def aV : Ast.Expr := ex (.var (.global "a")) aTy

/-- `g.i++`. -/
def giE : Ast.Expr := ex (.member gV 1 0) intTy
def incGiN : ExprNode := .incDec false true giE (.signed 32) intTy false
/-- `g.b[g.i++]`: the decay of `g.b`, plus the index, its indirection, and
the load, promoted to `int`. -/
def gbE : Ast.Expr := ex (.member gV 1 1) (.mk (.array charTy (.fixed 4)) {} none)
def decayGbN : ExprNode := .conv .arrayDecay gbE false false []
def addGbN : ExprNode := .ptrAdd (rv decayGbN (ptrTo charTy)) (rv incGiN intTy) 1 false
def derefGbN : ExprNode := .deref (rv addGbN (ptrTo charTy)) true
def loadGbN : ExprNode := .conv .lvalue (ex derefGbN charTy) false false []
def promoN : ExprNode := .conv .intPromotion (rv loadGbN charTy) false false []
/-- `a[g.b[g.i++]]++`. -/
def decayAN : ExprNode := .conv .arrayDecay aV false false []
def addAN : ExprNode := .ptrAdd (rv decayAN (ptrTo intTy)) (rv promoN intTy) 4 false
def derefAN : ExprNode := .deref (rv addAN (ptrTo intTy)) true
def incAN : ExprNode := .incDec false true (ex derefAN intTy) (.signed 32) intTy false
/-- `a[0]`. -/
def zeroE : Ast.Expr := rv (.intConst 0) intTy
def add0N : ExprNode := .ptrAdd (rv decayAN (ptrTo intTy)) zeroE 4 false
def deref0N : ExprNode := .deref (rv add0N (ptrTo intTy)) true
def load0N : ExprNode := .conv .lvalue (ex deref0N intTy) false false []
/-- `a[g.b[g.i++]]++ + a[0]`. -/
def plusN : ExprNode := .arith .add (.signed 32) (rv incAN intTy) (rv load0N intTy) false
def fullE : Ast.Expr := rv plusN intTy

/-! ### The frontend's shape -/

section Frontend
open Lean Elab Tactic VerifiedCC.C.SemTestsSmallGapsFrontend

/-- `e` with its source positions dropped, for the nodes of `fullE`. -/
partial def noLoc : Ast.Expr → Ast.Expr
  | .mk n ty cat _ => .mk (match n with
    | .conv k e a b _ => .conv k (noLoc e) a b []
    | .arith o k a b f => .arith o k (noLoc a) (noLoc b) f
    | .ptrAdd a b sz s => .ptrAdd (noLoc a) (noLoc b) sz s
    | .deref e s => .deref (noLoc e) s
    | .member e c i => .member (noLoc e) c i
    | .incDec p i e k t f => .incDec p i (noLoc e) k t f
    | n => n) ty cat default

def src : String := "union w { int i; char b[4]; } g; int a[4]; int f(void) { return a[g.b[g.i++]]++ + a[0]; }"

/-- **`fullE` is the frontend's expression**, source positions aside,
`wComp` its union (members, size, alignment, completeness) and
`PW.globals` its globals (linkage, status, alignment, no initialiser, so
zero-initialised as `m0`). -/
theorem frontend_deferred_shape : True := by
  run_tac do
    expectOk ((stmtsOf "" src).map fun ss => ss.findSome? fun
      | .ret (some e) => some (noLoc e == fullE)
      | _ => none) (some true)
    let .ok p := parse "" src | throwError "rejected"
    let some c := p.composites[1]? | throwError "no composite 1"
    let layout (c : Composite) := (c.isUnion, c.members, c.size, c.align, c.complete, c.hasFlexibleArray, c.packed)
    unless layout c == layout wComp do throwError "composite 1 is not wComp"
    let decl (g : GlobalVar) := (g.symbol, g.type, g.linkage, g.status, g.threadLocal, g.tlsModel, g.align,
      g.init, g.readOnly)
    unless p.globals.toList.map decl == PW.globals.toList.map decl do throwError "the globals are not PW's"
  trivial

end Frontend

/-! ### The runtime expression -/

/-- The silent steps of `Step` from `s` to `t`. -/
inductive Silent (E : EnvSpec) (log : List Event) : State → State → Prop
  | refl {s} : Silent E log s s
  | step {s s' t} : Step LW E log s none s' → Silent E log s' t → Silent E log s t

/-- A `Step.exprStep`, its `¬ ExprConflict` decided by `ncB`. -/
theorem Silent.red {E log e r r' e' c k stk m m' t} (hnc : ncB e = true) (hp : Plug e r r' e')
    (hb : r.isBuiltin = false) (hr : Red ⟨LW, aW⟩ r m r' m') (h : Silent E log (.expr e' c k aW stk m') t) :
    Silent E log (.expr e c k aW stk m) t :=
  .step (.exprStep (nc_of hnc) (PlugRed.of_plug hb hp) hr) h

def gbTy : QualType := .mk (.array charTy (.fixed 4)) {} none
def gLoc : RExpr := .loc (.blk 0 0 .whole) []
def aLoc : RExpr := .loc (.blk 1 0 .whole) []

/-- `g.b[i]`'s load with the index `i` as far as evaluated. -/
def loadGbR (i : RExpr) : RExpr :=
  .op loadGbN charTy [.op derefGbN charTy [.op addGbN (ptrTo charTy) [.op decayGbN (ptrTo charTy)
    [.op (.member gV 1 1) gbTy [gLoc]], i]]]
/-- `a[x]++` with the index `x` as far as evaluated. -/
def incAR (x : RExpr) : RExpr :=
  .op incAN intTy [.op derefAN intTy [.op addAN (ptrTo intTy) [.op decayAN (ptrTo intTy) [aLoc], x]]]
/-- `a[0]`. -/
def load0R : RExpr :=
  .op load0N intTy [.op deref0N intTy [.op add0N (ptrTo intTy) [.op decayAN (ptrTo intTy) [aLoc], .src zeroE]]]

/-- **The expression with `g` and `a` resolved**: `fullE` as a runtime
expression, its nodes started (`Red.unfold`), `g` and `a` their blocks
(`Red.globalVar`), the constant `0` not yet evaluated (`unfold_to_e0`). -/
def e0 : RExpr :=
  .op plusN intTy [incAR (.op promoN intTy [loadGbR (.op incGiN intTy [.op (.member gV 1 0) intTy [gLoc]])]), load0R]

/-- The touches of `a[0]`: read, and written by `a[0]++`. -/
def rA : Touch := ⟨false, 1, 0, 4, false, false, false, .plain⟩
def wA : Touch := ⟨true, 1, 0, 4, false, false, false, .plain⟩

theorem resolveB {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (hl : blk.alive = true)
    (ho : blk.isObject = true) (n al off : Nat) (hs : off + n ≤ blk.size) (h₁ : al ∣ blk.align) (h₂ : al ∣ off) :
    m.Resolve (.blk b off .whole) n al b off :=
  .blk hb hl ho hs (aligned_of _ _ _ off al hb h₁ h₂)

def XW : Ctx := ⟨LW, aW⟩

/-- The memories of the order: after `g.i++`'s store, with it deferred
(`g.i`'s old bytes back), after it is made, and after `a[0]++`. -/
def gOne : Block := Mem.setBytes gBlk 0 ((bytesOfInt 4 1).map .int)
def incGMem : Mem := (m0.commit (.blk 0 0 .whole) true).update 0 gOne
def gBack : Block := Mem.setBytes gOne 0 (Mem.getBytes gBlk 0 4)
def mD : Mem := incGMem.update 0 gBack
def stG : PendStore := ⟨0, 0, Mem.getBytes gOne 0 4, true⟩
def mF : Mem := mD.update 0 (Mem.setBytes gBack 0 stG.bytes)
def aOne : Block := Mem.setBytes aBlk 0 ((bytesOfInt 4 1).map .int)
def mI : Mem := (mF.commit (.blk 1 0 .whole) true).update 1 aOne

/-! The steps' redexes. -/

theorem gi_member : Red XW (.op (.member gV 1 0) intTy [gLoc]) m0 (.loc (.blk 0 0 .whole) []) m0 :=
  .member (mb := { name := some "i", type := intTy, offset := 0, align := 4 }) (sz := 4) rfl rfl
    (.blk (blk := gBlk) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
    (.blk (blk := gBlk) (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))

theorem gb_member : Red XW (.op (.member gV 1 1) gbTy [gLoc]) m0 (.loc (.blk 0 0 .whole) []) m0 :=
  .member (mb := { name := some "b", type := gbTy, offset := 0, align := 1 }) (sz := 4) rfl rfl
    (.blk (blk := gBlk) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
    (.blk (blk := gBlk) (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))

theorem gb_decay : Red XW (.op decayGbN (ptrTo charTy) [gLoc]) m0 (.val (.ptr (.blk 0 0 .whole)) []) m0 :=
  .arrayDecay rfl (resolveB (blk := gBlk) rfl rfl rfl 0 1 0 (by decide) (by decide) (by decide))

theorem gi_inc : Red XW (.op incGiN intTy [gLoc]) m0 (.val (.int 0) [rI, wI]) incGMem :=
  .incDec (c := .int 4 true) (al := 4) (kl := .int) (kc := .int) (r := 1) (x := 0) rfl rfl rfl rfl rfl
    (.ofLoad (.mk (blk := gBlk) (resolveB rfl rfl rfl 4 4 0 (by decide) (by decide) (by decide)) rfl
      (decode_ints [0, 0, 0, 0] (by decide))) (by simp))
    (by decide) (.mk (resolveB rfl rfl rfl 4 4 0 (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl)
    (by simp [WriteClash])

/-- **`g.i++` reads 0 and its store is deferred** (`Red.defer`). -/
theorem gi_defer : Red XW (.op incGiN intTy [gLoc]) m0 (.pend stG (.val (.int 0) [rI, wI])) mD :=
  .defer rfl (fun _ h => by cases h) gi_inc rfl rfl rfl rfl rfl

theorem gb_add : Red XW (.op addGbN (ptrTo charTy) [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 0) [rI, wI]]) mD
    (.val (.ptr (.blk 0 0 .whole)) [rI, wI]) mD :=
  .ptrAdd (noConflict_nil_left _) (.blk (blk := gBack) rfl rfl rfl (by decide) (by decide) (by decide))

/-- **`g.b[0]` reads 0, with the store still pending** (`Red.load`, in
`mD`, which holds `g.i`'s old bytes). -/
theorem deferred_read_old : Red XW (.op loadGbN charTy [.loc (.blk 0 0 .whole) [rI, wI]]) mD
    (.val (.int 0) [rI, wI, rB]) mD :=
  .load (c := .int 1 true) (al := 1) rfl rfl
    (.ofLoad (.mk (blk := gBack) (resolveB rfl rfl rfl 1 1 0 (by decide) (by decide) (by decide)) rfl
      (decode_ints [0] (by decide))) (by simp))
    (by unfold WriteClash Touch.Same; decide)

/-- **The store is made** (`Red.pendFire`), after the read. -/
theorem gi_fire (e : RExpr) : Red XW (.pend stG e) mD e mF := .pendFire (blk := gBack) rfl rfl

theorem gb_promo (fp : Footprint) : Red XW (.op promoN intTy [.val (.int 0) fp]) mF (.val (.int 0) fp) mF :=
  .conv (.int (k₂ := .int) (.inl rfl) rfl rfl)

/-- `a`'s block in `m`: `aBlk`, or `aOne` once `a[0]` is 1. -/
def ABlk (m : Mem) : Prop := ∃ blk, m.blocks 1 = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = 16 ∧
  blk.align = 16

theorem a_decay (m : Mem) (hb : ABlk m) :
    Red XW (.op decayAN (ptrTo intTy) [aLoc]) m (.val (.ptr (.blk 1 0 .whole)) []) m := by
  obtain ⟨blk, hb, hl, ho, hs, ha⟩ := hb
  exact .arrayDecay rfl (resolveB hb hl ho 0 4 0 (by simp) (by simp [ha]) (by decide))

theorem a_add (m : Mem) (hb : ABlk m) (n : ExprNode) (a i : Ast.Expr) (h : n = .ptrAdd a i 4 false)
    (fp : Footprint) : Red XW (.op n (ptrTo intTy) [.val (.ptr (.blk 1 0 .whole)) [], .val (.int 0) fp]) m
      (.val (.ptr (.blk 1 0 .whole)) fp) m := by
  obtain ⟨blk, hb, hl, ho, hs, -⟩ := hb
  subst h; exact .ptrAdd (noConflict_nil_left _) (.blk hb hl ho (by simp [hs]) (by simp) (by simp [hs]))

theorem aBlk_mF : ABlk mF := ⟨aBlk, rfl, rfl, rfl, rfl, rfl⟩
theorem aBlk_mI : ABlk mI := ⟨aOne, rfl, rfl, rfl, rfl, rfl⟩

/-- **`a[0]++`**: reads 0, stores 1 (`Red.incDec`). -/
theorem a_inc : Red XW (.op incAN intTy [.loc (.blk 1 0 .whole) [rI, wI, rB]]) mF (.val (.int 0) [rI, wI, rB, rA, wA]) mI :=
  .incDec (c := .int 4 true) (al := 4) (kl := .int) (kc := .int) (r := 1) (x := 0) rfl rfl rfl rfl rfl
    (.ofLoad (.mk (blk := aBlk) (resolveB rfl rfl rfl 4 4 0 (by decide) (by decide) (by decide)) rfl
      (decode_ints [0, 0, 0, 0] (by decide))) (by simp))
    (by decide) (.mk (resolveB rfl rfl rfl 4 4 0 (by decide) (by decide) (by decide)) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide)

/-- **`a[0]` is read** (`Red.load`): 1, after the increment's store. -/
theorem a0_load : Red XW (.op load0N intTy [.loc (.blk 1 0 .whole) []]) mI (.val (.int 1) [rA]) mI :=
  .load (c := .int 4 true) (al := 4) rfl rfl
    (.ofLoad (.mk (blk := aOne) (resolveB rfl rfl rfl 4 4 0 (by decide) (by decide) (by decide)) rfl
      (decode_ints [1, 0, 0, 0] (by decide))) (by simp))
    (by simp [WriteClash])

/-- `g` is block 0 and `a` block 1 (`Linked.resolve`). -/
theorem resolve_g : LW.resolve 0 "g" = some 0 := by decide
theorem resolve_a : LW.resolve 0 "a" = some 1 := by decide

/-- **From the source expression to `e0`**: every node is started
(`Red.unfold`) and `g` and `a` designate their blocks (`Red.globalVar`). -/
theorem unfold_to_e0 (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (t : State)
    (h : Silent E log (.expr e0 c k aW stk m0) t) : Silent E log (.expr (.src fullE) c k aW stk m0) t := by
  -- `a[g.b[g.i++]]++ + _`, `a[_]++`, `*_`, `a + _`, `a`.
  refine Silent.red (by decide) .here rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <|
    .kid (i := 0) rfl .here) rfl (.globalVar resolve_a) ?_
  -- The index: its promotion, the load, `*_`, `g.b + _`, `g.b`, `g`.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here)
    rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <|
    .kid (i := 0) rfl .here) rfl (.globalVar resolve_g) ?_
  -- `g.i++`, `g.i`, `g`.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <| .kid (i := 0) rfl .here)
    rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <| .kid (i := 0) rfl <|
    .kid (i := 0) rfl .here) rfl (.globalVar resolve_g) ?_
  -- `a[0]`: the load, `*_`, `a + 0`, `a`.
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <|
    .kid (i := 0) rfl .here) rfl (.globalVar resolve_a) ?_
  exact h

/-- From `e0`, the steps of the order that reads `g.b[0]` before the
store of `g.i++` (`Step.exprStep`, each with no conflict yet, `nc_of`)
lead to `Step.exprConflictUB` at the `+`, whose operands have
incremented and read `a[0]`. -/
theorem e0_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Silent E log (.expr e0 c k aW stk m0) .wrong := by
  -- `g.i` and `g.b` designate `g`, and `g.b` decays.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <| .kid (i := 0) rfl .here)
    rfl gi_member ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl gb_member ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl gb_decay ?_
  -- `g.i++` reads 0, its store deferred.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here)
    rfl gi_defer ?_
  -- The store is lifted out of `g.b + _`, `*_` and the load, each stepping under it.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (.pendLift (i := 1) rfl rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .pend .here)
    rfl gb_add ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (.pendLift (i := 0) rfl rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .kid (i := 0) rfl <| .pend .here)
    rfl .deref ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl .here)
    rfl (.pendLift (i := 0) rfl rfl) ?_
  -- `g.b[0]` reads 0 under the pending store.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl <| .pend .here)
    rfl deferred_read_old ?_
  -- The store is made; the index is promoted; `a[0]++`.
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <|
    .kid (i := 0) rfl .here)
    rfl (gi_fire _) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here)
    rfl (gb_promo _) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (a_decay mF aBlk_mF) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (a_add mF aBlk_mF addAN _ _ rfl _) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl .deref ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl a_inc ?_
  -- `a[0]` is read.
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (a_decay mI aBlk_mI) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here)
    rfl .intConst ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (a_add mI aBlk_mI add0N _ _ rfl _) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl .deref ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl a0_load ?_
  -- The `+`'s operands conflict: the increment of `a[0]` and its read.
  exact .step (.exprConflictUB ⟨_, _, _, .hole [], _, .here, 0, 1, _, _, by decide, rfl, rfl, by decide⟩) .refl

/-- **`a[g.b[g.i++]]++ + a[0]` is undefined** (C17 6.5p2), from its
source expression (`fullE`, the frontend's: `frontend_deferred_shape`),
in the unit's startup memory (`m0`, `m0_init`: `g.i` and `a` zero): in
the order that reads `g.b[0]` before the store of `g.i++`, the increment
is of `a[0]`, and the execution ends in `.wrong` when `a[0]` is read
(`unfold_to_e0`, `e0_wrong`). -/
theorem deferred_order_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Silent E log (.expr (.src fullE) c k aW stk m0) .wrong :=
  unfold_to_e0 E log c k stk _ (e0_wrong E log c k stk)

end VerifiedCC.C.SemTestsEvalOrderSteps
