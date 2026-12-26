/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncAsg

/-!
# `I op R`, `I` an increment, `R` a pure operand

lvcc's `exec_cmpInc` (`VerifiedCCLogic/IncCmp.lean`) covers `I op c` for a
constant `c`. nauty's `nextelement` tests `++w == m`, whose right operand
reads a variable. This file covers `I op R`, an integer comparison, for any pure `R` of
integer value (`pureVal`) whose reads
avoid `I`'s variable (`LoadsAvoid`) and whose values agree before and after
`I`'s store (`ValsAgree`), after `exec_asgInc`'s method
(`VerifiedCCLogic/IncAsg.lean`): `R` may be evaluated before or after the
store, which may be made at once or deferred past the comparison.

The forms (`CF`): the source; the node over `I`'s forms (`IFv`, before its
store) and `R`'s; the node with `I`'s value, the store made (`vd`); the
node under `I`'s pending store (`lift`); the comparison's value under the
store (`pval`); the value, the store made (`done`). Under `ICS.OK` and a
continuation that is not an `asm` operand's (`NotAsm`), every execution
reaches the comparison of `I`'s value with `R`'s, the store made
(`exec_cmpIncV`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The syntax and numbers of `I op R`: `I` is `.incDec pre inc lv k ct fe`
on the variable `lv`, whose cell at block `bx` holds `x` (`Inc`, with `s`,
`al`, `kl`, `r` as there); `y` is `R`'s value. -/
structure ICS where
  lv : Ast.Expr
  pre : Bool
  inc : Bool
  k : ArithKind
  ct : QualType
  fe : Bool
  tyI : QualType
  catI : ValueCat
  locI : SrcPos
  o : CmpOp
  kc : CmpKind
  R : Ast.Expr
  fe' : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  bx : BlockId
  n : Nat
  s : Bool
  al : Nat
  x : Int
  r : Int
  kl : IntKind
  y : Int

namespace ICS
variable (S : ICS)

/-- `I`. -/
abbrev I : Ast.Expr := .mk (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI S.catI S.locI
/-- `I op R`. -/
abbrev E : Ast.Expr := .mk (.cmp S.o S.kc S.I S.R S.fe') S.ty S.cat S.loc
/-- `I`'s value. -/
abbrev vI (T : Target) : Int := incVal T S.pre S.kl S.x S.r
/-- The value `I` stores. -/
abbrev wI (T : Target) : Int := convInt T S.kl S.r
/-- `I`'s pending store. -/
abbrev iP (T : Target) : PendStore := incPend S.bx S.n (S.wI T)
/-- The memory after `I`'s store. -/
abbrev mS (T : Target) (m : Mem) : Mem := storeMem m S.bx S.n (S.wI T)
/-- The comparison's value. -/
abbrev z (T : Target) : Int := cmpRes S.o (S.vI T) S.y

end ICS

/-- **The premises of `I op R`** (module documentation). -/
structure ICS.OK (L : Linked) (a : Act) (m : Mem) (S : ICS) : Prop where
  inc : Inc ⟨L, a⟩ m S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl
  kc : cmpIsInt S.kc
  rv : pureVal ⟨L, a⟩ m S.R = some S.y
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  avR : LoadsAvoid ⟨L, a⟩ m S.bx S.R

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : ICS)

/-- The forms of `I`, before its store. -/
inductive IFv : RExpr → Prop
  | src : IFv (.src S.I)
  | node {kl} : PE ⟨L, a⟩ m S.lv kl → IFv (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kl])
  | pend {fp} : WAt S.bx fp → IFv (.pend (S.iP L.target) (.val (.int (S.vI L.target)) fp))

/-- The forms of `I op R`, in the memory before `I`'s store or after it. -/
inductive CF : RExpr → Mem → Prop
  | src : CF (.src S.E) m
  | node {kI kR} : IFv L a m S kI → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      CF (.op (.cmp S.o S.kc S.I S.R S.fe') S.ty [kI, kR]) m
  | vd {fp kR} : WAt S.bx fp → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      CF (.op (.cmp S.o S.kc S.I S.R S.fe') S.ty [.val (.int (S.vI L.target)) fp, kR]) (S.mS L.target m)
  | lift {fp kR} : WAt S.bx fp → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      CF (.pend (S.iP L.target) (.op (.cmp S.o S.kc S.I S.R S.fe') S.ty [.val (.int (S.vI L.target)) fp, kR])) m
  | pval {fp} : CF (.pend (S.iP L.target) (.val (.int (S.z L.target)) fp)) m
  | done {fp} : CF (.val (.int (S.z L.target)) fp) (S.mS L.target m)

end

/-- The work left. -/
def cfW (lv R : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (ew lv + 3) + ew R + 6
  | .op _ _ [kI, kR] => 2 * incW lv kI + W kR + 3
  | .pend _ (.op _ _ [_, kR]) => W kR + 4
  | .pend _ _ => 1
  | _ => 0

/-! ### `I` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : ICS}

theorem IFv.not_done {k : RExpr} (h : IFv L a m S k) : k.done = none := by cases h <;> rfl

theorem IFv.wat {k : RExpr} (h : IFv L a m S k) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hl => simpa [RExpr.touched, touchedList] using wat_reads (bx := S.bx) hl.reads
  | pend hf => simpa [RExpr.touched] using hf

theorem IFv.nc {k : RExpr} (h : IFv L a m S k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hl => exact not_exprConflict_single hl
  | pend => exact not_exprConflict_pend

theorem IFv.not_loc {k : RExpr} (h : IFv L a m S k) : ∀ p fp, k ≠ .loc p fp := by
  intro p fp he; cases h <;> cases he

variable (hS : S.OK L a m)
include hS

theorem IFv.inert {k r₀ x k' : RExpr} (h : IFv L a m S k) (hp : Plug k r₀ x k') : Inert L a m r₀ := by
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

theorem IFv.inertRet {k r₀ x k' : RExpr} (h : IFv L a m S k) (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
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

theorem IFv.step {k r₀ x k' : RExpr} {m' : Mem} (h : IFv L a m S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') :
    (m' = m ∧ IFv L a m S k' ∧ incW S.lv k' < incW S.lv k) ∨
      (∃ fp, k' = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp ∧ m' = S.mS L.target m) := by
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

theorem IFv.exists {k : RExpr} (h : IFv L a m S k) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk hl =>
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hS.inc.red_exists (pre := S.pre) (fe := S.fe) (ty := S.tyI) hl (by simp [hdl])
        hS.inc.cell
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### The comparison node -/

section
variable {L : Linked} {a : Act} {M : Mem}

/-- The comparison node is inert when its comparison is of integers
(`cmpIsInt kc`) and its operands, once both done, are integers whose
footprints do not conflict. -/
theorem inert_cmpV {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {k₀ k₁ : RExpr}
    (hk : cmpIsInt kc) (hv : ∀ f₁ f₂, k₀.done = some f₁ → k₁.done = some f₂ →
      ∃ x y, k₀ = .val (.int x) f₁ ∧ k₁ = .val (.int y) f₂ ∧ NoConflict [f₁, f₂]) :
    Inert L a M (.op (.cmp o kc A B fe) ty [k₀, k₁]) := by
  have hex : ∀ m₀, (∀ k ∈ [k₀, k₁], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.cmp o kc A B fe) ty [k₀, k₁]) m₀ r' m' := by
    intro m₀ hd
    obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp (hd k₀ (by simp))
    obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp (hd k₁ (by simp))
    obtain ⟨x, y, rfl, rfl, hnc⟩ := hv f₁ f₂ hf₁ hf₂
    exact ⟨_, _, .cmpInt hk hnc⟩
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

end

/-! ### Steps -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : ICS} (hS : S.OK L a m)
include hS

theorem ICS.OK.agM {M : Mem} (hM : M = m ∨ M = S.mS L.target m) : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀ := by
  rcases hM with rfl | rfl
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agR

theorem ICS.OK.rvM {M : Mem} (hM : M = m ∨ M = S.mS L.target m) : pureVal ⟨L, a⟩ M S.R = some S.y := by
  rw [(hS.agM hM S.R .refl).1]; exact hS.rv

/-- The value of `R`, once done. -/
theorem ICS.OK.r_done {kR : RExpr} (hR : PE ⟨L, a⟩ m S.R kR) {fp : Footprint} (hd : kR.done = some fp) :
    kR = .val (.int S.y) fp ∧ Reads fp := by
  obtain ⟨v, f, hv, hf, rfl⟩ := hR.done_val (by simp [hd]) (by simp [hS.rv])
  rw [hS.rv] at hv; cases hv
  simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

omit hS in
theorem nc_pairV {fp : Footprint} {kR : RExpr} (hf : WAt S.bx fp) (hR : PE ⟨L, a⟩ m S.R kR)
    (ha : TAvoid S.bx kR) : ¬ KidsConflict (unseqKids (.cmp S.o S.kc S.I S.R S.fe')
      [.val (.int (S.vI L.target)) fp, kR]) := by
  obtain ⟨h₁, h₂⟩ := hR.not_conflict ha (g := fp) hf
  exact not_kidsConflict_pair h₂ h₁

theorem ICS.OK.inert_vd {M : Mem} {fp : Footprint} {kR : RExpr} (hf : WAt S.bx fp) (hR : PE ⟨L, a⟩ m S.R kR)
    (ha : TAvoid S.bx kR) :
    Inert L a M (.op (.cmp S.o S.kc S.I S.R S.fe') S.ty [.val (.int (S.vI L.target)) fp, kR]) :=
  inert_cmpV hS.kc fun f₁ f₂ hd₁ hd₂ => by
    simp [RExpr.done] at hd₁; subst hd₁
    obtain ⟨h₁, h₂⟩ := hR.not_conflict ha hf
    obtain ⟨rfl, hf₂⟩ := hS.r_done hR hd₂
    exact ⟨_, _, rfl, rfl, noConflict_pair h₂ h₁⟩

theorem ICS.OK.inert_node {M : Mem} {kI kR : RExpr} (hI : IFv L a m S kI) :
    Inert L a M (.op (.cmp S.o S.kc S.I S.R S.fe') S.ty [kI, kR]) :=
  inert_cmpV hS.kc fun f₁ f₂ hd₁ _ => by rw [hI.not_done] at hd₁; cases hd₁

omit hS in
theorem CF.nc {k : RExpr} {M : Mem} (h : CF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hI hR ha =>
    refine not_exprConflict_two hI.nc (hR.not_exprConflict) ?_
    obtain ⟨h₁, h₂⟩ := hR.not_conflict ha hI.wat
    exact not_kidsConflict_pair h₂ h₁
  | vd hf hR ha =>
    exact not_exprConflict_two (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1) hR.not_exprConflict
      (nc_pairV hf hR ha)
  | lift hf hR ha =>
    exact not_exprConflict_pend' (not_exprConflict_two (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1)
      hR.not_exprConflict (nc_pairV hf hR ha))
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

omit hS in
theorem CF.inM {k : RExpr} {M : Mem} (h : CF L a m S k M) : M = m ∨ M = S.mS L.target m := by
  cases h <;> simp

theorem CF.inert {k r₀ x k' : RExpr} {M : Mem} (h : CF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  have hag := hS.agM h.inM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hI hR ha =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_node hI
    · exact hI.inert hS hp'
    · exact hR.inert_agree hag hp'
  | vd hf hR ha =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_vd hf hR ha
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    · exact hR.inert_agree hag hp'
  | lift hf hR ha =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_vd hf hR ha
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
      · exact hR.inert_agree hag hp'
  | pval =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem CF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : CF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  have hag := hS.agM h.inM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hI hR ha =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_node hI
    · exact hI.inertRet hS hp'
    · exact hR.inertRet_agree hag hp'
  | vd hf hR ha =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_vd hf hR ha
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    · exact hR.inertRet_agree hag hp'
  | lift hf hR ha =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_vd hf hR ha
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
      · exact hR.inertRet_agree hag hp'
  | pval =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

omit hS in
/-- The comparison at the node, its operands values. -/
theorem red_cmpV {X : Ctx} {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {v : Int}
    {M M' : Mem} {fp : Footprint} {kR r' : RExpr} (hk : cmpIsInt kc) (hRp : ∀ st e, kR ≠ .pend st e)
    (hred : Red X (.op (.cmp o kc A B fe) ty [.val (.int v) fp, kR]) M r' M') :
    M' = M ∧ ∃ y fR, kR = .val (.int y) fR ∧ r' = .val (.int (cmpRes o v y)) (fp ++ fR) := by
  cases hred with
  | cmpInt _ _ => exact ⟨rfl, _, _, rfl, rfl⟩
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi
    | 1, hi => simp at hi; exact absurd hi (hRp _ _)
  | _ =>
    have := cmpIsInt_flt (T := X.L.target) hk
    first
    | (simp_all [cmpIsInt, vmStride]; done)
    | (cases kc <;> simp_all [cmpIsInt, vmStride]; done)

omit hS in
/-- The node's step with its first operand not done: the lift of its
pending store. -/
theorem red_cmpNode {X : Ctx} {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType}
    {M M' : Mem} {kI kR r' : RExpr} (hk : cmpIsInt kc) (hId : kI.done = none) (hRp : ∀ st e, kR ≠ .pend st e)
    (hred : Red X (.op (.cmp o kc A B fe) ty [kI, kR]) M r' M') :
    ∃ st e, kI = .pend st e ∧ r' = .pend st (.op (.cmp o kc A B fe) ty [e, kR]) ∧ M' = M := by
  cases hred with
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; subst hi; exact ⟨_, _, rfl, rfl, rfl⟩
    | 1, hi => simp at hi; exact absurd hi (hRp _ _)
  | _ =>
    have := cmpIsInt_flt (T := X.L.target) hk
    first
    | (simp_all [cmpIsInt, vmStride, RExpr.done]; done)
    | (cases kc <;> simp_all [cmpIsInt, vmStride, RExpr.done]; done)

theorem ICS.OK.good : Good ⟨L, a⟩ m S.R := .inl (by simp [hS.rv])

theorem CF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : CF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : CF L a m S k' M' ∧ cfW S.lv S.R k' < cfW S.lv S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.src hS.good) TAvoid.src, by simp [cfW, incW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kI kR hI hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kI', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · obtain ⟨st, e', rfl, rfl, rfl⟩ := red_cmpNode hS.kc hI.not_done (fun _ _ he => by subst he; exact hR.not_pend) hred
      cases hI with
      | pend hf => exact ⟨.lift hf hR htR, by simp [cfW, incW]; omega⟩
    · rcases hI.step hS hp' hred with ⟨rfl, hI', hw⟩ | ⟨fp, rfl, hf, rfl⟩
      · exact ⟨.node hI' hR htR, by simp [cfW]; omega⟩
      · refine ⟨.vd hf hR htR, ?_⟩
        cases hI <;> simp [cfW, incW, Wl] <;> omega
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR htR hp' hred
      exact ⟨.node hI hR' htR', by simp [cfW]; omega⟩
  | @vd fp kR hf hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kI', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
      obtain ⟨he, -⟩ := hS.r_done hR rfl
      cases he
      exact ⟨.done, by simp [cfW]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree hS.agR hS.avR htR hp' hred
      exact ⟨.vd hf hR' htR', by simp [cfW]; omega⟩
  | @lift fp kR hf hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.vd hf hR htR, by simp [cfW, incW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kI', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
        obtain ⟨he, -⟩ := hS.r_done hR rfl
        cases he
        exact ⟨.pval, by simp [cfW]⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR htR hp' hred
        exact ⟨.lift hf hR' htR', by simp [cfW]; omega⟩
  | pval =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.done, by simp [cfW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem CF.exists {k : RExpr} {M : Mem} (h : CF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | node hI hR htR =>
    obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hI.exists hS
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
  | lift => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | pval => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd

end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {S : ICS}

/-- **`I op R` evaluates silently** to the comparison of `I`'s value with
`R`'s, `I`'s store made, under `S.OK` and a continuation that is not an
`asm` operand's. -/
theorem exec_cmpIncV (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (S.z L.target)) fp) ec k a stk (S.mS L.target m))
      (.expr (.src S.E) ec k a stk m) := by
  suffices key : ∀ r M, CF L a m S r M →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (S.z L.target)) fp) ec k a stk (S.mS L.target m))
        (.expr r ec k a stk M) from key _ _ .src
  intro r
  induction hw : cfW S.lv S.R r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro M h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      have hstep : ∀ {l st}, Step L E log (.expr r ec k a stk M) l st →
          l = none ∧ ∃ r' M', st = .expr r' ec k a stk M' ∧ CF L a m S r' M' ∧
            cfW S.lv S.R r' < cfW S.lv S.R r := by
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

/-- **`if (I op R) t else e`**, split on the comparison's value. -/
theorem exec_iteIncV (hS : S.OK L a m) {t e : Stmt} {k : Cont} {stk : List Frame}
    (ht : S.z L.target ≠ 0 → Exec L E log Q (.stmt t k a stk (S.mS L.target m)))
    (he : S.z L.target = 0 → Exec L E log Q (.stmt e k a stk (S.mS L.target m))) :
    Exec L E log Q (.stmt (.ite S.E t e) k a stk m) := by
  refine Exec.det .iteS (by intro l s hs; cases hs <;> simp_all) ?_
  refine (exec_cmpIncV hS notAsm_ite).bind ?_
  rintro _ ⟨fp, rfl⟩
  refine only_iteV.exec ?_
  by_cases hx : S.z L.target = 0
  · simpa [hx] using he hx
  · simpa [hx] using ht hx

end

end VerifiedCC.Logic.VCG
