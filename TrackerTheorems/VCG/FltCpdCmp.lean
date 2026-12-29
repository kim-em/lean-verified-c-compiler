/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FltCpd
import TrackerTheorems.VCG.AsgCmpV

/-!
# `if ((lv op= R) cmp C)`, a floating compound compared with a constant

nauty.c:693's `MULTIPLY` tests `(stats->grpsize1 *= index) >= 1e10`: a
floating comparison whose left operand is the bare compound assignment
`A` (`lv op= R`, `CpdLF`, `FltCpd.lean`) and whose right operand `C` is a
floating constant (`FltCst`). After `AsgCmpV.lean`'s method: `A`'s node
either makes its store at once or defers it (`Red.defer`); a deferred
store either fires while the compound is still the comparison's operand,
or is lifted past the comparison's node (`Red.pendLift`) and may stay
pending while the comparison computes its value; and `C` may step before
or after the store. `C` reads nothing, so no reads of it need
to avoid `A`'s block.

Covered: `C` a floating constant of `A`'s format (not any pure operand),
and `A` as `CpdLF` covers it (the computation type the left operand's
own, here `double op= double`; `R` a floating constant or an `IntFlt`
usual arithmetic conversion, with `IntFlt`'s premises: an integer
expression `pureVal` evaluates, of at most 64 bits, not an explicit
cast). The comparison is of each result `z` `A`'s arithmetic permits
(`FCpdRes`) with `C`'s value: the rules quantify over every such `z`.

The forms (`FCF`): the source; the node over `A`'s forms before its store
(`CSLF`, not done) and `C`'s (`FC`); the node with `A`'s value, the store
made (`vd`); the node under `A`'s pending store (`lift`); the comparison's
value under the store (`pval`); the value, the store made (`done`).

* `reach_cmpFCpd`: each execution reaches the comparison's value for its
  own permitted result, the store of that result made; the continuation
  is taken for every permitted result.
* `reach_iteFCpd`, `reach_vcg_iteFCpdAt`: the `if` over it, and its frame
  rule (`reach_vcg_asgFltConstAt`'s frame).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The value of a floating comparison: `1` if it holds, else `0`. For
operands not of the format `fltCmp` gives `none` and this helper falls
back to `0`; the comparison rules establish the format (`FltOf`) before
using it. -/
def fltCmpRes (f : FFmt) (o : CmpOp) (x y : Val) : Int :=
  match fltCmp f o x y with
  | some true => 1
  | _ => 0

theorem fltCmp_some {f : FFmt} (o : CmpOp) {x y : Val} (hx : FltOf f x) (hy : FltOf f y) :
    ∃ t, fltCmp f o x y = some t := by
  cases f <;> cases x <;> cases y <;> simp_all [FltOf, fltCmp]

theorem fltCmpRes_eq {f : FFmt} {o : CmpOp} {x y : Val} {t : Bool} (h : fltCmp f o x y = some t) :
    fltCmpRes f o x y = if t then 1 else 0 := by
  cases t <;> simp [fltCmpRes, h]

/-- The syntax and numbers of `A cmp C`: `A` is `lhs op= rhs`, through the
slot at offset `off` of block `b`, of format `f` and alignment `al`,
holding `x`, `rhs` of value `y`; `C` of value `cv`. -/
structure FCC where
  lhs : Ast.Expr
  rhs : Ast.Expr
  o : ArithOp
  k : ArithKind
  ct : QualType
  tc : ConvKind
  fc : ConvKind
  fe : Bool
  tyA : QualType
  catA : ValueCat
  locA : SrcPos
  co : CmpOp
  kc : CmpKind
  C : Ast.Expr
  fe' : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  b : BlockId
  off : Nat
  f : FFmt
  al : Nat
  x : Val
  y : Val
  cv : Val

namespace FCC
variable (S : FCC)

/-- `A`'s node. -/
abbrev nd : ExprNode := .compoundAssign S.o S.k S.lhs S.rhs S.ct S.tc S.fc S.fe
/-- `A`. -/
abbrev A : Ast.Expr := .mk S.nd S.tyA S.catA S.locA
/-- The comparison's node. -/
abbrev cn : ExprNode := .cmp S.co S.kc S.A S.C S.fe'
/-- `A cmp C`. -/
abbrev E : Ast.Expr := .mk S.cn S.ty S.cat S.loc
/-- The memory after `A`'s store of `z`. -/
abbrev mA (m : Mem) (z : Val) : Mem := VerifiedCC.Logic.setMem m S.b S.off (fltBytes S.f z)
/-- `A`'s pending store of `z`. -/
abbrev aP (z : Val) : PendStore := cpdLFPend S.b S.off S.f z
/-- The comparison's value for `A`'s result `z`. -/
abbrev res (z : Val) : Int := fltCmpRes S.f S.co z S.cv
/-- `A` is in its forms before its store. -/
abbrev AFv (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop :=
  CSLF ⟨L, a⟩ m S.nd S.lhs S.rhs S.tyA S.catA S.locA S.b S.off S.f S.o S.x S.y r m ∧ r.done = none
/-- `z` is a result `A`'s arithmetic permits. -/
abbrev Res (z : Val) : Prop := FCpdRes S.f S.o S.x S.y z

end FCC

/-- **The premises of `A cmp C`** (module documentation). -/
structure FCC.OK (L : Linked) (a : Act) (m : Mem) (S : FCC) : Prop where
  cpd : CpdLF ⟨L, a⟩ m S.lhs S.rhs S.o S.k S.ct S.tc S.fc S.b S.off S.f S.al S.x S.y
  kc : cmpFltOf L.target S.kc = some S.f
  cst : FltCst ⟨L, a⟩ S.C S.f S.cv

/-- The forms of `A cmp C`, in the memory before `A`'s store or after it. -/
inductive FCF (L : Linked) (a : Act) (m : Mem) (S : FCC) : RExpr → Mem → Prop
  | src : FCF L a m S (.src S.E) m
  | node {kA kC} : S.AFv L a m kA → FC S.C S.cv kC → FCF L a m S (.op S.cn S.ty [kA, kC]) m
  | vd {z fp kC} : S.Res z → FC S.C S.cv kC → FCF L a m S (.op S.cn S.ty [.val z fp, kC]) (S.mA m z)
  | lift {z fp kC} : S.Res z → FC S.C S.cv kC → FCF L a m S (.pend (S.aP z) (.op S.cn S.ty [.val z fp, kC])) m
  | pval {z fp} : S.Res z → FCF L a m S (.pend (S.aP z) (.val (.int (S.res z)) fp)) m
  | done {z fp} : S.Res z → FCF L a m S (.val (.int (S.res z)) fp) (S.mA m z)

/-- The work left. -/
def fcfW (lhs rhs C : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (esz lhs + esz rhs + 4) + esz C + 4
  | .op _ _ [kA, kC] => 2 * cpdLFW lhs rhs kA + μ kC + 3
  | .pend _ (.op _ _ [_, kC]) => μ kC + 4
  | .pend _ _ => 1
  | _ => 0

/-! ### The comparison's node -/

section
variable {L : Linked} {a : Act} {M : Mem}

/-- A floating comparison node is inert when, its operands done, they are
values of the format with footprints that do not conflict. -/
theorem inert_cmpF {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {k₀ k₁ : RExpr}
    {f : FFmt} (hk : cmpFltOf L.target kc = some f) (hv : ∀ f₁ f₂, k₀.done = some f₁ → k₁.done = some f₂ →
      ∃ x y, FltOf f x ∧ FltOf f y ∧ k₀ = .val x f₁ ∧ k₁ = .val y f₂ ∧ NoConflict [f₁, f₂]) :
    Inert L a M (.op (.cmp o kc A B fe) ty [k₀, k₁]) := by
  have hex : ∀ m₀, (∀ k ∈ [k₀, k₁], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.cmp o kc A B fe) ty [k₀, k₁]) m₀ r' m' := by
    intro m₀ hd
    obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp (hd k₀ (by simp))
    obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp (hd k₁ (by simp))
    obtain ⟨x, y, hx, hy, rfl, rfl, hnc⟩ := hv f₁ f₂ hf₁ hf₂
    obtain ⟨t, ht⟩ := fltCmp_some o hx hy
    exact ⟨_, _, .cmpFlt hk hnc ht⟩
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
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
    slice := fun hs => hex _ hs.1 }

end

/-- The floating comparison node's step with its first operand a value,
its second without a pending store (`hRp`): the second was a value, and
the step is `Red.cmpFlt`'s, memory unchanged. -/
theorem red_cmpF {X : Ctx} {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {f : FFmt}
    {v : Val} {M M' : Mem} {fp : Footprint} {kR r' : RExpr} (hk : cmpFltOf X.L.target kc = some f)
    (hRp : ∀ st e, kR ≠ .pend st e)
    (hred : Red X (.op (.cmp o kc A B fe) ty [.val v fp, kR]) M r' M') :
    M' = M ∧ ∃ y fR, kR = .val y fR ∧ r' = .val (.int (fltCmpRes f o v y)) (fp ++ fR) := by
  cases hred with
  | cmpFlt hk' _ ht =>
    rw [hk] at hk'; cases hk'
    exact ⟨rfl, _, _, rfl, by rw [fltCmpRes_eq ht]⟩
  | cmpInt hi => have := (cmpIsInt_flt (T := X.L.target) hi).1; simp_all
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi
    | 1, hi => simp at hi; exact absurd hi (hRp _ _)
  | _ =>
    first
    | (simp [cmpFltOf] at hk; done)
    | (simp_all [vmStride, cmpFltOf, cmpCplxOf]; done)
    | (cases kc <;> simp_all [cmpFltOf, cmpCplxOf]; done)

/-- A step of the floating comparison node, its first operand not done and
its second without a pending store (`hRp`; otherwise the second's store
could be lifted): the lift of the first's pending store. -/
theorem red_cmpNodeF {X : Ctx} {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {f : FFmt}
    {M M' : Mem} {kI kR r' : RExpr} (hk : cmpFltOf X.L.target kc = some f) (hId : kI.done = none)
    (hRp : ∀ st e, kR ≠ .pend st e) (hred : Red X (.op (.cmp o kc A B fe) ty [kI, kR]) M r' M') :
    ∃ st e, kI = .pend st e ∧ r' = .pend st (.op (.cmp o kc A B fe) ty [e, kR]) ∧ M' = M := by
  cases hred with
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; subst hi; exact ⟨_, _, rfl, rfl, rfl⟩
    | 1, hi => simp at hi; exact absurd hi (hRp _ _)
  | _ =>
    first
    | (simp [cmpFltOf] at hk; done)
    | (simp_all [vmStride, RExpr.done, cmpFltOf, cmpCplxOf]; done)
    | (cases kc <;> simp_all [cmpFltOf, cmpCplxOf, RExpr.done]; done)

/-! ### The forms' steps -/

theorem FC.touched {rhs : Ast.Expr} {w : Val} {r : RExpr} (h : FC rhs w r) : r.touched = [] := by
  cases h <;> rfl

theorem not_conflict_nil' {f : Footprint} : ¬ Conflict f [] := by simp [Conflict]

theorem not_conflict_nil'' {f : Footprint} : ¬ Conflict [] f := by simp [Conflict]

section
variable {L : Linked} {a : Act} {m : Mem} {S : FCC}

theorem not_exprConflict_cmpFC {kA kC : RExpr} (hA : ¬ ExprConflict kA) (hC : FC S.C S.cv kC) :
    ¬ ExprConflict (.op S.cn S.ty [kA, kC]) :=
  not_exprConflict_two hA (not_exprConflict_of_reads hC.reads)
    (not_kidsConflict_pair (by rw [hC.touched]; exact not_conflict_nil') (by rw [hC.touched]; exact not_conflict_nil''))

theorem FCF.nc {k : RExpr} {M : Mem} (h : FCF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hA hC => exact not_exprConflict_cmpFC hA.1.nc hC
  | vd _ hC => exact not_exprConflict_cmpFC (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1) hC
  | lift _ hC =>
    exact not_exprConflict_pend' (not_exprConflict_cmpFC (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1) hC)
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

theorem FCF.inM {k : RExpr} {M : Mem} (h : FCF L a m S k M) : M = m ∨ ∃ z, S.Res z ∧ M = S.mA m z := by
  cases h <;> first | exact .inl rfl | exact .inr ⟨_, ‹_›, rfl⟩

variable (hS : S.OK L a m)
include hS

theorem FCC.OK.inert_vd {M : Mem} {z : Val} {fp : Footprint} {kC : RExpr} (hz : S.Res z) (hC : FC S.C S.cv kC) :
    Inert L a M (.op S.cn S.ty [.val z fp, kC]) :=
  inert_cmpF hS.kc fun f₁ f₂ hd₁ hd₂ => by
    simp [RExpr.done] at hd₁; subst hd₁
    obtain ⟨rfl, -⟩ := hC.done hd₂
    have hf₂ : f₂ = [] := by cases hC <;> simp_all [RExpr.done]
    subst hf₂
    exact ⟨_, _, hz.fltOf, FOp.fltOf (m := m) (.inl hS.cst), rfl, rfl, noConflict_nil⟩

theorem FCC.OK.inert_node {M : Mem} {kA kC : RExpr} (hA : S.AFv L a m kA) :
    Inert L a M (.op S.cn S.ty [kA, kC]) :=
  inert_cmpF hS.kc fun f₁ f₂ hd₁ _ => by rw [hA.2] at hd₁; cases hd₁

theorem FCF.inert {k r₀ x k' : RExpr} {M : Mem} (h : FCF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hA hC =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_node hA
    · exact hA.1.inert hS.cpd hA.2 _ _ _ hp'
    · exact hC.inert hS.cst _ _ _ hp'
  | vd hz hC =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_vd hz hC
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    · exact hC.inert hS.cst _ _ _ hp'
  | lift hz hC =>
    cases hp with
    | here => exact hS.cpd.inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_vd hz hC
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
      · exact hC.inert hS.cst _ _ _ hp'
  | pval =>
    cases hp with
    | here => exact hS.cpd.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem FCF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : FCF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hA hC =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_node hA
    · exact hA.1.inertRet hS.cpd hA.2 _ _ _ hp'
    · exact hC.inertRet hS.cst _ _ _ hp'
  | vd hz hC =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_vd hz hC
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    · exact hC.inertRet hS.cst _ _ _ hp'
  | lift hz hC =>
    cases hp with
    | here => exact hS.cpd.inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_vd hz hC
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
      · exact hC.inertRet hS.cst _ _ _ hp'
  | pval =>
    cases hp with
    | here => exact hS.cpd.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

omit hS in
/-- `C`'s value, once done. -/
theorem FC.c_done {kC : RExpr} (hC : FC S.C S.cv kC) {y : Val} {fR : Footprint} (he : kC = .val y fR) :
    y = S.cv ∧ fR = [] := by
  subst he; cases hC; exact ⟨rfl, rfl⟩

theorem FCF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : FCF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : FCF L a m S k' M' ∧ fcfW S.lhs S.rhs S.C k' < fcfW S.lhs S.rhs S.C k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node ⟨.src, rfl⟩ .src, by simp [fcfW, cpdLFW, μ]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kA kC hA hC =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kC', hp', rfl⟩
    · obtain ⟨st, e', rfl, rfl, rfl⟩ := red_cmpNodeF hS.kc hA.2 (fun _ _ he => by subst he; cases hC) hred
      obtain ⟨hA₁, -⟩ := hA
      cases hA₁ with
      | pend hz => exact ⟨.lift hz hC, by simp [fcfW, cpdLFW]; omega⟩
    · have hw := (hA.1.red hS.cpd hA.2 hp' hred).2
      have h' := (hA.1.red hS.cpd hA.2 hp' hred).1
      cases hd' : kA'.done with
      | none =>
        obtain rfl := h'.mem hd'
        exact ⟨.node ⟨h', hd'⟩ hC, by simp only [fcfW]; omega⟩
      | some _ =>
        cases h' with
        | done hz => exact ⟨.vd hz hC, by simp only [fcfW, cpdLFW] at hw ⊢; omega⟩
        | _ => simp [RExpr.done] at hd'
    · obtain ⟨rfl, hC', hw⟩ := hC.step hS.cst hp' hred
      exact ⟨.node hA hC', by simp only [fcfW]; omega⟩
  | @vd z fp kC hz hC =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kC', hp', rfl⟩
    · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpF hS.kc (fun _ _ he => by subst he; cases hC) hred
      obtain ⟨rfl, rfl⟩ := hC.c_done rfl
      exact ⟨.done hz, by simp [fcfW]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · obtain ⟨rfl, hC', hw⟩ := hC.step hS.cst hp' hred
      exact ⟨.vd hz hC', by simp only [fcfW, cpdLFW]; omega⟩
  | @lift z fp kC hz hC =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.cpd.red_pend hred
      exact ⟨.vd hz hC, by simp [fcfW, cpdLFW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kC', hp', rfl⟩
      · obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpF hS.kc (fun _ _ he => by subst he; cases hC) hred
        obtain ⟨rfl, rfl⟩ := hC.c_done rfl
        exact ⟨.pval hz, by simp [fcfW]⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      · obtain ⟨rfl, hC', hw⟩ := hC.step hS.cst hp' hred
        exact ⟨.lift hz hC', by simp only [fcfW]; omega⟩
  | @pval z fp hz =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.cpd.red_pend hred
      exact ⟨.done hz, by simp [fcfW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem FCF.exists {k : RExpr} {M : Mem} (h : FCF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  have hslot := hS.cpd.slot
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | node hA hC =>
    obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hA.1.exists hS.cpd hA.2
    exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
  | @vd z fp kC hz hC =>
    cases hdC : kC.done with
    | none =>
      obtain ⟨r₀, x', r', hp, hb, hred⟩ := hC.progress hS.cst hdC
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
    | some fC =>
      obtain ⟨rfl, -⟩ := hC.done hdC
      have hf : fC = [] := by cases hC <;> simp_all [RExpr.done]
      subst hf
      obtain ⟨t, ht⟩ := fltCmp_some S.co hz.fltOf (FOp.fltOf (m := m) (.inl hS.cst))
      exact ⟨_, _, _, _, .here, .cmpFlt hS.kc noConflict_nil ht, rfl⟩
  | lift =>
    obtain ⟨blk, hb, hok, -⟩ := hslot
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLFPend] using hb) hok.2.1, rfl⟩
  | pval =>
    obtain ⟨blk, hb, hok, -⟩ := hslot
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLFPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : FCC}

/-- **`A cmp C` evaluates silently**, under a continuation that is not an
inline-assembly operand's (`NotAsm`), to the comparison of a result `A`'s
arithmetic permits with `C`'s value, `A`'s store of that result made,
into a block not protected: each execution reaches one such result, and
the continuation is taken for every such result. -/
theorem reach_cmpFCpd (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K S.b) (hI : I (.expr (.src S.E) ec k a stk m, log))
    (hk : ∀ z fp, S.Res z → I (.expr (.val (.int (S.res z)) fp) ec k a stk (S.mA m z), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (S.res z)) fp) ec k a stk (S.mA m z), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.E) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.E) ec k a stk m) rfl (FCF L a m S) (fcfW S.lhs S.rhs S.C)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r M h
    rcases h.inM with rfl | ⟨z, -, rfl⟩
    · exact Kept.refl _
    · exact Kept.setMem hK _ _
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
    | done hz => exact hk _ _ hz hI'
    | _ => simp [RExpr.done] at hd

/-- **`if (A cmp C) t else e`**, `A`'s store into a block not protected,
for every result `A`'s arithmetic permits. -/
theorem reach_iteFCpd (hIK : IKeep I K) (hS : S.OK L a m) {t e : Stmt} {k : Cont} {stk : List Frame}
    (hK : ¬ K S.b) (hI : I (.stmt (.ite S.E t e) k a stk m, log))
    (hk : ∀ z, S.Res z → I (.stmt (if S.res z ≠ 0 then t else e) k a stk (S.mA m z), log) →
      Reach (openLTS L E) I W Q (.stmt (if S.res z ≠ 0 then t else e) k a stk (S.mA m z), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite S.E t e) k a stk m, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpFCpd hIK hS notAsm_ite hK hI₀ fun z _ hz hI₁ => Only.reachSame hIK only_iteV rfl rfl hI₁ (hk z hz)

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if ((lv op= R) cmp C) tb else eb`** (nauty.c:693's
`if ((stats->grpsize1 *= index) >= 1e10)`), the comparison's left operand
the bare floating compound assignment: covered are `CpdLF`'s compounds
(the computation type the left operand's own, here `double op= double`;
`R` a floating constant `FltCst` or an `IntFlt` usual arithmetic
conversion of an integer expression `pureVal` evaluates, of at most 64
bits) into a block whose frame entries, if it has any, all have layout
`.obj`, and `C` a floating constant of the same format (`FltCst`). For
**every** result `z` the compound's arithmetic permits (`FCpdRes`), the
branch the comparison of `z` with `C`'s value picks, with
`reach_vcg_asgFltConstAt`'s frame after the write (`FrB.setMemAt`), the
bound of `K`, and the cell read back as `z`'s bits. -/
theorem reach_vcg_iteFCpdAt (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : FCC} (hS : S.OK L A M)
    (hs : ∀ s ∈ flat Sc, s.b = S.b → ∃ n al, s.lay = .obj n al) {tS eS : Stmt} (hKb : ¬ K S.b)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.ite S.E tS eS) k A stk M, log))
    (h : ∀ z, S.Res z →
      FrB heap L (S.mA m₀ z) A Sc (S.mA M z) →
      (∀ b', K b' → b' < (S.mA m₀ z).next) →
      cellValAt (S.mA M z) S.b S.off S.f.bytes false S.al = some (fltBits z) →
      I (.stmt (if S.res z ≠ 0 then tS else eS) k A stk (S.mA M z), log) →
      Reach (openLTS L E) I W Q (.stmt (if S.res z ≠ 0 then tS else eS) k A stk (S.mA M z), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite S.E tS eS) k A stk M, log) :=
  reach_iteFCpd hIK hS hKb hI fun z hz => by
    have hF' := hF.setMemAt (bs := (bytesOfInt S.f.bytes (fltBits z)).map AByte.int) StoreOK.ints hs S.off
    rw [← fltBytes_eq_of hz.fltOf] at hF'
    exact h z hz hF' (by simpa using hK) (cellValAt_fltBytes_of hS.cpd.slot hz.fltOf)

end

end VerifiedCC.Logic.VCG
