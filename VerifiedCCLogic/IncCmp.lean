/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncDec
import VerifiedCCLogic.Assign
import VerifiedCCLogic.Rules

/-!
# A comparison of `x++` or `x--` with a constant

`x-- > 0` (`while (d-- > 0)`), and in general `I op c` for `I` a prefix
or postfix `++`/`--` on an integer variable (as `exec_incDec`'s, `Inc`)
and `c` an integer constant, compared as integers (`cmpIsInt`): the
operand `I` is evaluated as `exec_incDec` evaluates it, the constant to
itself, unsequenced (C17 6.5p1), and the node compares the values
(`Red.cmpInt`, C17 6.5.8p6, 6.5.9p3). The store of `I` may be made at
once or deferred (`Red.defer`); a deferred one stays pending past the
comparison (`Red.pendLift`: the comparison's value computation need not
wait for its operand's side effect, 6.5p1) and is made before the value
is used (`Red.pendFire`). Either way the expression evaluates silently
to the comparison of `I`'s value (`incVal`) with `c`, the new value
stored (`exec_cmpInc`). The constant reads nothing, so the operands'
footprints do not conflict.

`exec_whileInc` is the test of a `while` loop on such a condition.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The forms of the constant operand: its source, and its value. -/
inductive CK (C : Ast.Expr) (c : Int) : RExpr → Prop
  | src : CK C c (.src C)
  | val : CK C c (.val (.int c) [])

/-- The forms of the evaluation of `I op C`, `I` the increment
`.mk (.incDec pre inc lhs k ct fe) tyI catI locI`: the source; the node
over `I`'s forms (`IS`, with the memory each is in) and `C`'s; the node
with `I`'s pending store lifted over it; the comparison's value under
the pending store; and the value, the store made. `v` is `I`'s value,
`w` the value stored, `z` the comparison's result. -/
inductive CIS (X : Ctx) (m : Mem) (pre inc : Bool) (lhs : Ast.Expr) (k : ArithKind) (ct : QualType) (fe : Bool)
    (tyI : QualType) (catI : ValueCat) (locI : SrcPos) (o : CmpOp) (kc : CmpKind) (C : Ast.Expr) (c : Int) (fe' : Bool)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (v w z : Int) : RExpr → Mem → Prop
  | src : CIS X m pre inc lhs k ct fe tyI catI locI o kc C c fe' ty cat loc b n v w z
      (.src (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) C fe') ty cat loc)) m
  | node {kI kC m'} : IS X m pre inc lhs k ct fe tyI catI locI b n v w kI m' → CK C c kC →
      CIS X m pre inc lhs k ct fe tyI catI locI o kc C c fe' ty cat loc b n v w z
        (.op (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) C fe') ty [kI, kC]) m'
  | lift {fp kC} : CK C c kC →
      CIS X m pre inc lhs k ct fe tyI catI locI o kc C c fe' ty cat loc b n v w z
        (.pend (incPend b n w) (.op (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) C fe') ty
          [.val (.int v) fp, kC])) m
  | pval {fp} : CIS X m pre inc lhs k ct fe tyI catI locI o kc C c fe' ty cat loc b n v w z
      (.pend (incPend b n w) (.val (.int z) fp)) m
  | done {fp} : CIS X m pre inc lhs k ct fe tyI catI locI o kc C c fe' ty cat loc b n v w z
      (.val (.int z) fp) (storeMem m b n w)

/-- The work left in the constant operand. -/
def ckW : RExpr → Nat
  | .src _ => 1
  | _ => 0

/-- The work left in the evaluation. -/
def cisW (lhs : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (ew lhs + 3) + 5
  | .op _ _ [kI, kC] => 2 * incW lhs kI + ckW kC + 3
  | .pend _ (.op _ _ [_, kC]) => ckW kC + 4
  | .pend _ _ => 1
  | _ => 0

section
variable {X : Ctx} {m : Mem} {C : Ast.Expr} {c : Int}

theorem CK.touched {k : RExpr} (h : CK C c k) : k.touched = [] := by cases h <;> rfl

theorem CK.not_pend {k : RExpr} (h : CK C c k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

/-- The constant's source steps to its value. -/
theorem CK.red {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k r₀ x r' : RExpr} {m₀ m' : Mem}
    (h : CK (.mk (.intConst c) ty cat loc) c k) (hp : Plug k r₀ x r') (hr : Red X r₀ m₀ x m') :
    r' = .val (.int c) [] ∧ m' = m₀ ∧ k = .src (.mk (.intConst c) ty cat loc) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hr with
    | intConst => exact ⟨rfl, rfl, rfl⟩
    | unfold hk => simp [kidsOf] at hk
    | vmUnfold hk => simp [vmKids] at hk
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hr

theorem CK.inert {L : Linked} {a : Act} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k r₀ x r' : RExpr}
    (h : CK (.mk (.intConst c) ty cat loc) c k) (hp : Plug k r₀ x r') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem CK.inert_ret {L : Linked} {a : Act} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k r₀ x r' : RExpr}
    (h : CK (.mk (.intConst c) ty cat loc) c k) (hp : PlugRet k r₀ x r') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

end

/-- Two operands whose second reads and writes nothing do not conflict. -/
theorem not_kidsConflict_nil {n : ExprNode} {k₁ k₂ : RExpr} (h : k₂.touched = []) :
    ¬ KidsConflict (unseqKids n [k₁, k₂]) := by
  intro hc
  obtain ⟨i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩ := hc.of_unseq
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 0, 1, _, hj => simp at hj; subst hj; rw [h] at hy; cases hy
  | 1, 0, hi, _ => simp at hi; subst hi; rw [h] at hx; cases hx
  | 1, 1, _, _ => exact hij rfl

theorem noConflict_nil {f : Footprint} : NoConflict [f, []] := by
  intro i j f₁ f₂ hij hi hj hc
  obtain ⟨x, hx, y, hy, -⟩ := hc
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 0, 1, _, hj => simp at hj; subst hj; cases hy
  | 1, 0, hi, _ => simp at hi; subst hi; cases hx
  | 1, 1, _, _ => exact hij rfl

section
variable {L : Linked} {a : Act} {m : Mem}

/-- **The comparison node is inert** whatever its operands' forms, when
its operands, once values, are integers (a comparison of integers,
`cmpIsInt`), the second being the constant. -/
theorem inert_cmpInc {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {k₀ k₁ : RExpr} {c : Int}
    (hk : cmpIsInt kc) (h₀ : ∀ v fp, k₀ = .val v fp → ∃ x, v = .int x) (h₀l : ∀ p fp, k₀ ≠ .loc p fp)
    (h₁ : k₁ = .src B ∨ k₁ = .val (.int c) []) : Inert L a m (.op (.cmp o kc A B fe) ty [k₀, k₁]) := by
  have hex : ∀ m₀, (∀ k ∈ [k₀, k₁], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.cmp o kc A B fe) ty [k₀, k₁]) m₀ r' m' := by
    intro m₀ hd
    have hd₁ := hd k₁ (by simp)
    rcases h₁ with rfl | rfl
    · simp [RExpr.done] at hd₁
    have hd₀ := hd k₀ (by simp)
    cases k₀ with
    | val v fp =>
      obtain ⟨x, rfl⟩ := h₀ v fp rfl
      exact ⟨_, _, .cmpInt hk noConflict_nil⟩
    | loc p fp => exact absurd rfl (h₀l p fp)
    | _ => simp [RExpr.done] at hd₀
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
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ hs.1 }

/-- A pending store over anything is inert at its own position when it
can fire. -/
theorem inert_pendInc {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType} {b n : Nat} {s : Bool}
    {al : Nat} {x r : Int} {kl : IntKind} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {w : Int} {e : RExpr} :
    Inert L a m (.pend (incPend b n w) e) := ha.inert_pend

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType} {b n : Nat}
  {s : Bool} {al : Nat} {x r : Int} {kl : IntKind} {pre fe : Bool} {tyI : QualType} {catI : ValueCat} {locI : SrcPos}
  {o : CmpOp} {kc : CmpKind} {c : Int} {tyC : QualType} {catC : ValueCat} {locC : SrcPos} {fe' : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos}

/-- The value form of `I`: an integer. -/
theorem IS.val_int {v w : Int} {kI : RExpr} {m' : Mem}
    (h : IS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI b n v w kI m') :
    ∀ v' fp, kI = .val v' fp → ∃ x, v' = .int x := by
  intro v' fp he; cases h <;> cases he; exact ⟨_, rfl⟩

theorem IS.not_loc {v w : Int} {kI : RExpr} {m' : Mem}
    (h : IS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI b n v w kI m') : ∀ p fp, kI ≠ .loc p fp := by
  intro p fp he; cases h <;> simp_all

theorem cmpIsInt_flt {T : Target} {kc : CmpKind} (hk : cmpIsInt kc) : cmpFltOf T kc = none ∧ cmpCplxOf T kc = none := by
  cases kc <;> simp_all [cmpIsInt, cmpFltOf, cmpCplxOf]

/-- Abbreviation of the comparison's result. -/
abbrev cmpRes (o : CmpOp) (v c : Int) : Int := if cmpNum o v c then 1 else 0

/-- **The steps of the evaluation.** -/
theorem step_CIS {E : EnvSpec} {log : List Event} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) (hk : cmpIsInt kc)
    {e : RExpr} {m' : Mem}
    (h : CIS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI o kc (.mk (.intConst c) tyC catC locC) c fe' ty cat loc b n
      (incVal L.target pre kl x r) (convInt L.target kl r) (cmpRes o (incVal L.target pre kl x r) c) e m')
    (hd : e.done = none) {ec : ExprCont} {kc' : Cont} {stk : List Frame} (hc : NotAsm ec) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e ec kc' a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' ec kc' a stk m'' ∧
      CIS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI o kc (.mk (.intConst c) tyC catC locC) c fe' ty cat loc b n
        (incVal L.target pre kl x r) (convInt L.target kl r) (cmpRes o (incVal L.target pre kl x r) c) e' m'' ∧
      cisW lhs e' < cisW lhs e := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src .src, by simp [cisW, incW, ckW] <;> omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kI kC _ hI hC =>
    -- the memory `m'` is `m` but for `I`'s value form
    have hm' : (∀ fp, kI ≠ .val (.int (incVal L.target pre kl x r)) fp) → m' = m := by
      intro hne; cases hI with
      | done => exact absurd rfl (hne _)
      | _ => rfl
    have hinI : ∀ r₀ x r', Plug kI r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x' r' hp
      cases hI with
      | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
      | node hl =>
        rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
        · exact ha.inert_node hl
        · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      | pend =>
        cases hp with
        | here => exact ha.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
      | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
    have hinIr : ∀ r₀ x r', PlugRet kI r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x' r' hp
      cases hI with
      | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
      | node hl =>
        rcases plugRet_single hp with rfl | ⟨_, hp'⟩
        · exact ha.inert_node hl
        · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      | pend =>
        cases hp with
        | here => exact ha.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
      | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
    have hC' : kC = .src (.mk (.intConst c) tyC catC locC) ∨ kC = .val (.int c) [] := by
      cases hC <;> simp
    have hroot : Inert L a m' (.op (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty [kI, kC]) :=
      inert_cmpInc hk hI.val_int hI.not_loc hC'
    have hncI : ¬ ExprConflict kI := by
      cases hI with
      | src => exact not_exprConflict_src
      | node hl => exact not_exprConflict_single hl
      | pend => exact not_exprConflict_pend
      | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1
    have hnc : ¬ ExprConflict (.op (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty [kI, kC]) := by
      rintro ⟨n', ty', kids, r', e', hp, hcf⟩
      rcases plug_pair hp with ⟨he, -⟩ | ⟨kI', hp', -⟩ | ⟨kC', hp', -⟩
      · cases he; exact not_kidsConflict_nil hC.touched hcf
      · exact hncI ⟨n', ty', kids, _, _, hp', hcf⟩
      · cases hC with
        | src => cases (plug_src hp').1
        | val => cases (plug_val hp').1
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by
        rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
        · exact hroot
        · exact hinI _ _ _ hp'
        · exact hC.inert hp')
      (fun r₀ x r' hp => by
        rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
        · exact hroot
        · exact hinIr _ _ _ hp'
        · exact hC.inert_ret hp')
      hnc hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kI', hp', rfl⟩ | ⟨kC', hp', rfl⟩
    · -- the node itself: the comparison, or the lift of `I`'s pending store
      cases hred with
      | cmpInt _ _ =>
        cases hC
        cases hI with
        | done => exact ⟨.done, by simp [cisW]⟩
      | @pendLift _ _ _ i _ _ _ _ hi =>
        match i, hi with
        | 0, hi =>
          simp at hi; subst hi
          cases hI with
          | pend => exact ⟨.lift hC, by simp [cisW, incW]; omega⟩
        | 1, hi => simp at hi; subst hi; exact absurd rfl (hC.not_pend)
      | _ => cases hC <;> cases hI <;> simp_all [cmpIsInt_flt hk, cmpIsInt, vmStride]
    · -- a step of `I`
      refine ⟨?_, ?_⟩
      · cases hI with
        | src =>
          obtain ⟨rfl, rfl⟩ := plug_src hp'
          cases hred with
          | unfold hk' =>
            simp [kidsOf] at hk'; subst hk'
            have hl : Good ⟨L, a⟩ m lhs := by
              obtain ⟨rr, t, l, rfl, hb, -⟩ := ha.var
              exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
            exact .node (.node (.src hl)) hC
          | vmUnfold hk' => simp [vmKids] at hk'
        | @node kk hl =>
          rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
          · rcases ha.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
            · exact .node .done hC
            · exact .node .pend hC
          · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hl
            obtain ⟨rfl, hx, -⟩ := red_PE he₀ hred
            exact .node (.node (back hx)) hC
        | pend =>
          cases hp' with
          | here =>
            obtain ⟨rfl, rfl⟩ := ha.red_pend hred
            exact .node .done hC
          | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred
        | done => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      · have : incW lhs kI' < incW lhs kI := by
          cases hI with
          | src =>
            obtain ⟨rfl, rfl⟩ := plug_src hp'
            cases hred with
            | unfold hk' => simp [kidsOf] at hk'; subst hk'; simp [incW, Wl, W]
            | vmUnfold hk' => simp [vmKids] at hk'
          | @node kk hl =>
            rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
            · rcases ha.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ <;> simp [incW]
            · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hl
              obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
              have := plug_W hp'' hw
              simp [incW, Wl]; omega
          | pend =>
            cases hp' with
            | here => obtain ⟨rfl, rfl⟩ := ha.red_pend hred; simp [incW]
            | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred
          | done => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
        simp [cisW]; omega
    · -- a step of the constant: the memory is unchanged
      obtain ⟨rfl, rfl, rfl⟩ := hC.red hp' hred
      exact ⟨.node hI .val, by simp [cisW, ckW]⟩
  | @lift fp kC hC =>
    have hC' : kC = .src (.mk (.intConst c) tyC catC locC) ∨ kC = .val (.int c) [] := by
      cases hC <;> simp
    have hroot : Inert L a m (.op (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty [.val (.int (incVal L.target pre kl x r)) fp, kC]) :=
      inert_cmpInc hk (fun v fp' he => by cases he; exact ⟨_, rfl⟩) (by intros; simp) hC'
    have hnc : ¬ ExprConflict (.pend (incPend b n (convInt L.target kl r)) (.op (.cmp o kc
        (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC) fe') ty
        [.val (.int (incVal L.target pre kl x r)) fp, kC])) := by
      rintro ⟨n', ty', kids, r', e', hp, hcf⟩
      cases hp with
      | pend hp =>
        rcases plug_pair hp with ⟨he, -⟩ | ⟨kI', hp', -⟩ | ⟨kC', hp', -⟩
        · cases he; exact not_kidsConflict_nil hC.touched hcf
        · cases (plug_val hp').1
        · cases hC with
          | src => cases (plug_src hp').1
          | val => cases (plug_val hp').1
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by
        cases hp with
        | here => exact ha.inert_pend
        | pend hp =>
          rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
          · exact hroot
          · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
          · exact hC.inert hp')
      (fun r₀ x r' hp => by
        cases hp with
        | here => exact ha.inert_pend
        | pend hp =>
          rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
          · exact hroot
          · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
          · exact hC.inert_ret hp')
      hnc hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.node .done hC, by simp [cisW, incW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kI', hp', rfl⟩ | ⟨kC', hp', rfl⟩
      · cases hred with
        | cmpInt _ _ => cases hC; exact ⟨.pval, by simp [cisW]⟩
        | @pendLift _ _ _ i _ _ _ _ hi =>
          match i, hi with
          | 0, hi => simp at hi
          | 1, hi => simp at hi; subst hi; exact absurd rfl (hC.not_pend)
        | _ => cases hC <;> simp_all [cmpIsInt_flt hk, cmpIsInt, vmStride]
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      · obtain ⟨rfl, rfl, rfl⟩ := hC.red hp' hred
        exact ⟨.lift .val, by simp [cisW, ckW]⟩
  | @pval fp =>
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by
        cases hp with
        | here => exact ha.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val)
      (fun r₀ x r' hp => by
        cases hp with
        | here => exact ha.inert_pend
        | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val)
      not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [cisW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem CIS.not_exprConflict {v w z : Int} {e : RExpr} {m' : Mem}
    (h : CIS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI o kc (.mk (.intConst c) tyC catC locC) c fe' ty cat loc b n
      v w z e m') : ¬ ExprConflict e := by
  cases h with
  | src => exact not_exprConflict_src
  | node hI hC =>
    have hncI : ∀ {kI m₁}, IS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI b n v w kI m₁ → ¬ ExprConflict kI := by
      intro kI m₁ hI
      cases hI with
      | src => exact not_exprConflict_src
      | node hl => exact not_exprConflict_single hl
      | pend => exact not_exprConflict_pend
      | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1
    rintro ⟨n', ty', kids, r', e', hp, hcf⟩
    rcases plug_pair hp with ⟨he, -⟩ | ⟨kI', hp', -⟩ | ⟨kC', hp', -⟩
    · cases he; exact not_kidsConflict_nil hC.touched hcf
    · exact hncI hI ⟨n', ty', kids, _, _, hp', hcf⟩
    · cases hC with
      | src => cases (plug_src hp').1
      | val => cases (plug_val hp').1
  | lift hC =>
    rintro ⟨n', ty', kids, r', e', hp, hcf⟩
    cases hp with
    | pend hp =>
      rcases plug_pair hp with ⟨he, -⟩ | ⟨kI', hp', -⟩ | ⟨kC', hp', -⟩
      · cases he; exact not_kidsConflict_nil hC.touched hcf
      · cases (plug_val hp').1
      · cases hC with
        | src => cases (plug_src hp').1
        | val => cases (plug_val hp').1
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

theorem step_CIS_exists {E : EnvSpec} {log : List Event} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl)
    (hk : cmpIsInt kc) {v w z : Int} {e : RExpr} {m' : Mem}
    (h : CIS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI o kc (.mk (.intConst c) tyC catC locC) c fe' ty cat loc b n
      v w z e m')
    (hd : e.done = none) {ec : ExprCont} {kc' : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr e ec kc' a stk m') none st := by
  have hnc := h.not_exprConflict
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal ha.cell
  cases h with
  | src => exact step_of_red hnc rfl .here (.unfold rfl)
  | node hI hC =>
    cases hI with
    | src => exact step_of_red hnc rfl (.kid (i := 0) rfl .here) (.unfold rfl)
    | @node kk hl =>
      cases hdl : kk.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl (.kid (i := 0) rfl hp)) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha.red_exists (pre := pre) (fe := fe) (ty := tyI) hl (by simp [hdl]) ha.cell
        exact step_of_red hnc rfl (.kid (i := 0) rfl .here) hred
    | pend => exact step_of_red hnc rfl (.kid (i := 0) rfl .here) (.pendFire (by simpa [incPend] using hb) hok.2.1)
    | done =>
      cases hC with
      | src => exact step_of_red hnc rfl (.kid (i := 1) rfl .here) .intConst
      | val => exact step_of_red hnc rfl .here (.cmpInt hk noConflict_nil)
  | lift hC => exact step_of_red hnc rfl .here (.pendFire (by simpa [incPend] using hb) hok.2.1)
  | pval => exact step_of_red hnc rfl .here (.pendFire (by simpa [incPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **`I op c` evaluates silently** to the comparison of `I`'s value
(`incVal`) with `c`, the new value stored. -/
theorem exec_cmpInc {E : EnvSpec} {log : List Event} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl)
    (hk : cmpIsInt kc) {ec : ExprCont} {kc' : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (cmpRes o (incVal L.target pre kl x r) c)) fp) ec kc' a stk
        (storeMem m b n (convInt L.target kl r)))
      (.expr (.src (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC)
        fe') ty cat loc)) ec kc' a stk m) := by
  suffices key : ∀ e m', CIS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI o kc (.mk (.intConst c) tyC catC locC) c fe'
      ty cat loc b n (incVal L.target pre kl x r) (convInt L.target kl r) (cmpRes o (incVal L.target pre kl x r) c) e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (cmpRes o (incVal L.target pre kl x r) c)) fp) ec kc' a stk
        (storeMem m b n (convInt L.target kl r))) (.expr e ec kc' a stk m') from key _ _ .src
  intro e
  induction hw : cisW lhs e using Nat.strongRecOn generalizing e with
  | ind w ih =>
    intro m' h
    cases hd : e.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_CIS_exists ha hk h hd) (fun l st hs => (step_CIS ha hk h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_CIS ha hk h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

variable {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **A `while` loop's test on `I op c`**, split on its value; the loop
goes on with the new value of `I`'s variable stored. -/
theorem exec_whileInc (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) (hk : cmpIsInt kc) {body : Stmt}
    {kc' : Cont} {stk : List Frame}
    (ht : cmpRes o (incVal L.target pre kl x r) c ≠ 0 →
      Exec L E log Q (.stmt body (.loopWhile (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body kc') a stk (storeMem m b n (convInt L.target kl r))))
    (hf : cmpRes o (incVal L.target pre kl x r) c = 0 →
      Exec L E log Q (.stmt .null kc' a stk (storeMem m b n (convInt L.target kl r)))) :
    Exec L E log Q (.stmt (.while (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
      (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body) kc' a stk m) := by
  refine only_whileS.exec <| (exec_cmpInc ha hk notAsm_whileCond).bind ?_
  rintro _ ⟨fp, rfl⟩
  refine only_whileV.exec ?_
  by_cases hx : cmpRes o (incVal L.target pre kl x r) c = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

end

end VerifiedCC.Logic
