/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallEff

/-!
# `*(O + I) = g()`

`IncAsg`'s assignment `*(O + I) = R` (`buf[len++] = next_digit();`) with
its right operand a call `g()` without arguments (`GC`): `exec_asgIncCall`.

The call and the left operand are unsequenced (C17 6.5.16p3), so the call
is made at any point of the left operand's evaluation the semantics
allows: before `I` is evaluated, after its value is known with its store
made, or with the store still pending (`.pend`, under which the call is
not made, `Step.call` needing `rmwOpen = false`, but `CallStep` is
handled for it all the same). The forms (`CF`) are `IncAsg`'s, the right
operand `g()` before the call (`CallN`) or its value (`RF`), indexed by
the base memory `mb` `I`'s store is relative to. The call returns in a
memory the callee's relation `Rr` gives; the premises say that this is
again a base memory (`G`), or `I`'s store over one, and the forms move
to it (`DF.rebase0`, `DF.rebase1`): `O` and `I`'s variable have the
same values in every base memory (`ValsAgree`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### The call -/

/-- The call `g()` with no arguments, `g` a function variable designating
the block `bf`. -/
structure GC where
  r : VarRef
  t : QualType
  lv : SrcPos
  pT : QualType
  lf : SrcPos
  fty : FunType
  gen : Bool
  ty : QualType
  cat : ValueCat
  l : SrcPos
  bf : BlockId

namespace GC
variable (g : GC)

/-- `g()`. -/
abbrev E : Ast.Expr := callNE g.r g.t g.lv g.pT g.lf #[] g.fty g.gen g.ty g.cat g.l

/-- `g()` as it is evaluated in `m`, before the call. -/
abbrev N (X : Ctx) (m : Mem) (k : RExpr) : Prop :=
  CallN X m g.r g.t g.lv g.pT g.lf #[] g.fty g.gen g.ty g.cat g.l g.bf k

/-- `g()` ready to be made. -/
abbrev ready : RExpr := readyN g.r g.t g.lv g.pT g.lf #[] g.fty g.gen g.ty g.bf []

end GC

section
variable {X : Ctx} {m M : Mem} {g : GC}

theorem GC.N.mem {k : RExpr} (h : g.N X m k) : g.N X M k := by
  cases h with
  | src => exact .src
  | op hf ha => cases ha; exact .op hf.mem .nil

theorem GC.N.touched {k : RExpr} (h : g.N X m k) : k.touched = [] := by
  cases h with
  | src => rfl
  | op hf ha =>
    cases ha
    cases hf with
    | src => simp [RExpr.touched, touchedList]
    | op hk => rcases hk.var_cases with rfl | ⟨b, -, rfl⟩ <;> simp [RExpr.touched, touchedList]
    | val => simp [RExpr.touched, touchedList]

/-- The right operand: `g()` before the call, or its value `w`. -/
inductive RF (X : Ctx) (g : GC) (w : Val) : Bool → RExpr → Prop
  | call {m k} : g.N X m k → RF X g w false k
  | val : RF X g w true (.val w [])

variable {w : Val} {k : RExpr} {b : Bool}

theorem RF.touched (h : RF X g w b k) : k.touched = [] := by
  cases h with
  | call hc => exact hc.touched
  | val => rfl

theorem RF.reads (h : RF X g w b k) : Reads k.touched := by rw [h.touched]; exact reads_nil

theorem RF.avoid {bx : BlockId} (h : RF X g w b k) : TAvoid bx k := fun t ht => by
  rw [h.touched] at ht; cases ht

theorem RF.nc (h : RF X g w b k) : ¬ ExprConflict k := not_exprConflict_of_reads h.reads

theorem RF.done (h : RF X g w b k) (hd : k.done.isSome) : ∃ fp, Reads fp ∧ k = .val w fp := by
  cases h with
  | call hc => simp [hc.done] at hd
  | val => exact ⟨[], reads_nil, rfl⟩

theorem RF.val_b (h : RF X g w b k) (hd : k.done.isSome) : b = true := by
  cases h with
  | call hc => simp [hc.done] at hd
  | val => rfl

/-- At `g()` ready, the call is still to be made. -/
theorem RF.ready_b (h : RF X g w b g.ready) : b = false := by
  cases b
  · rfl
  · generalize hk : g.ready = k at h
    cases h
    simp at hk

theorem RF.not_pend (h : RF X g w b k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h with
  | call hc => cases hc <;> simp
  | val => simp

theorem RF.redexes {L : Linked} {a : Act} (h : RF ⟨L, a⟩ g w b k) : Redexes L a M k := by
  cases h with
  | call hc => exact (hc.mem (M := M)).redexes
  | val => exact .val

theorem RF.not_plugRet_hole {fp : Footprint} {y k' : RExpr} (h : RF X g w b k) (hp : PlugRet k (.hole fp) y k') :
    False := by
  cases h with
  | call hc => exact hc.not_plugRet_hole hp
  | val => cases (plugRet_val hp).1
end

/-! ### `IncAsg`'s forms: no hole, and a move to another base memory -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {fp : Footprint} {y k' : RExpr}

theorem PE.not_plugRet_hole {X : Ctx} {e : Ast.Expr} {k : RExpr} (h : PE X m e k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  obtain ⟨_, he⟩ := plugRet_PE hp h; cases he

theorem IF.not_plugRet_hole {k : RExpr} (h : IF L a m S k) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | node hk =>
    rcases plugRet_single hp with he | ⟨_, hp'⟩
    · cases he
    · exact hk.not_plugRet_hole hp'
  | pend => cases hp with
    | pend hp' => cases (plugRet_val hp').1

theorem PV.not_plugRet_hole {k : RExpr} (h : PV L a m S k) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | node hk =>
    rcases plugRet_pair hp with he | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · cases he
    · exact hk.not_plugRet_hole hp'
    · cases (plugRet_val hp').1
  | val => cases (plugRet_val hp).1

theorem PF.not_plugRet_hole {k : RExpr} {M : Mem} (h : PF L a m S k M) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | node hk _ hi =>
    rcases plugRet_pair hp with he | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · cases he
    · exact hk.not_plugRet_hole hp'
    · exact hi.not_plugRet_hole hp'
  | vd hv => exact hv.not_plugRet_hole hp
  | vp hv => cases hp with
    | pend hp' => exact hv.not_plugRet_hole hp'

theorem LV.not_plugRet_hole {k : RExpr} (h : LV L a m S k) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with he | ⟨_, hp'⟩
    · cases he
    · exact hv.not_plugRet_hole hp'
  | loc => cases (plugRet_loc hp).1

theorem DF.not_plugRet_hole {k : RExpr} {M : Mem} (h : DF L a m S k M) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | node hk =>
    rcases plugRet_single hp with he | ⟨_, hp'⟩
    · cases he
    · exact hk.not_plugRet_hole hp'
  | vd hv => exact hv.not_plugRet_hole hp
  | vp hv => cases hp with
    | pend hp' => exact hv.not_plugRet_hole hp'

variable {m' : Mem}

theorem IF.rebase (hlv : ∀ e₀, Sub e₀ S.lv → ValsAgree ⟨L, a⟩ m' m e₀) {k : RExpr} (h : IF L a m S k) :
    IF L a m' S k := by
  cases h with
  | src => exact .src
  | node hk => exact .node (hk.agree hlv)
  | pend hf => exact .pend hf

theorem PV.rebase (hO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ m' m e₀) {k : RExpr} (h : PV L a m S k) :
    PV L a m' S k := by
  cases h with
  | node hk ht hf => exact .node (hk.agree hO) ht hf
  | val hf => exact .val hf

theorem LV.rebase (hO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ m' m e₀) {k : RExpr} (h : LV L a m S k) :
    LV L a m' S k := by
  cases h with
  | node hv => exact .node (hv.rebase hO)
  | loc hf => exact .loc hf

/-- `*(O + I)` in the base memory itself (`I`'s store not made) moves to
another base memory. -/
theorem DF.rebase0 (hO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ m' m e₀)
    (hlv : ∀ e₀, Sub e₀ S.lv → ValsAgree ⟨L, a⟩ m' m e₀) (hne : S.mS L.target m ≠ m) {k : RExpr} {M : Mem}
    (h : DF L a m S k M) (hM : M = m) : DF L a m' S k m' := by
  cases h with
  | src => exact .src
  | node hk =>
    cases hk with
    | src => exact .node .src
    | node hk hO' hI => exact .node (.node (hk.agree hO) hO' (hI.rebase hlv))
    | vd => exact (hne hM).elim
    | vp hv => exact .node (.vp (hv.rebase hO))
  | vd => exact (hne hM).elim
  | vp hv => exact .vp (hv.rebase hO)

/-- `*(O + I)` after `I`'s store over the base memory moves to the store
over another. -/
theorem DF.rebase1 (hO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ m' m e₀) (hne : S.mS L.target m ≠ m)
    {k : RExpr} {M : Mem} (h : DF L a m S k M) (hM : M = S.mS L.target m) : DF L a m' S k (S.mS L.target m') := by
  cases h with
  | src => exact (hne hM.symm).elim
  | node hk =>
    cases hk with
    | src => exact (hne hM.symm).elim
    | node => exact (hne hM.symm).elim
    | vd hv => exact .node (.vd (hv.rebase hO))
    | vp => exact (hne hM.symm).elim
  | vd hv => exact .vd (hv.rebase hO)
  | vp => exact (hne hM.symm).elim
end

/-! ### The forms of `*(O + I) = g()` -/

section
variable (L : Linked) (a : Act) (S : IAS) (g : GC)

/-- `*(O + I) = g()`. -/
abbrev IAS.AC : Ast.Expr := .mk (.assign S.Lx g.E) S.ty S.cat S.loc

/-- The forms of `*(O + I) = g()`, for the base memory `mb`: `IncAsg`'s
(`AF`), the right operand one of `RF`. -/
inductive CF (mb : Mem) : Bool → RExpr → Mem → Prop
  | src : CF mb false (.src (S.AC g)) mb
  | node {b kL kR M} : DF L a mb S kL M → RF ⟨L, a⟩ g S.w b kR → CF mb b (.op (.assign S.Lx g.E) S.ty [kL, kR]) M
  | vp {b kL kR} : LV L a mb S kL → RF ⟨L, a⟩ g S.w b kR →
      CF mb b (.pend (S.iP L.target) (.op (.assign S.Lx g.E) S.ty [kL, kR])) mb
  | done {fp} : CF mb true (.val S.w fp) (setMem (S.mS L.target mb) S.bo S.off S.bs)
  | pA {fp} : CF mb true (.pend S.aP (.val S.w fp)) (S.mS L.target mb)
  | pI {fp} : CF mb true (.pend (S.iP L.target) (.val S.w fp)) (setMem mb S.bo S.off S.bs)
  | pIA {fp} : CF mb true (.pend (S.iP L.target) (.pend S.aP (.val S.w fp))) mb
end

/-- The work left in `*(O + I) = g()`. -/
def cW (O lv Rc : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (2 * (ew O + 2 * (ew lv + 3) + 3) + 2) + esz Rc + 3
  | .op _ _ [kL, kR] => 2 * dW O lv kL + μ kR + 2
  | .pend _ k => cW O lv Rc k + 1
  | _ => 0

section
variable {L : Linked} {a : Act} {mb : Mem} {S : IAS} {g : GC} {b : Bool}

theorem CF.nc {k : RExpr} {M : Mem} (h : CF L a S g mb b k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hL hR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads hR.avoid hL.wat
    exact not_exprConflict_two hL.nc hR.nc (not_kidsConflict_pair hc.2 hc.1)
  | vp hL hR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads hR.avoid hL.wat
    exact not_exprConflict_pend' (not_exprConflict_two hL.nc hR.nc (not_kidsConflict_pair hc.2 hc.1))
  | done => exact not_exprConflict_val
  | pA => exact not_exprConflict_pend
  | pI => exact not_exprConflict_pend
  | pIA => exact not_exprConflict_pend' not_exprConflict_pend

variable (hS : S.OK L a mb)
include hS

theorem CF.plug {k r₀ x k' : RExpr} {M : Mem} (h : CF L a S g mb b k M) (hp : Plug k r₀ x k') :
    InertOrCall L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact .inl (inert_src (by intros; simp))
  | node hL hR =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact .inl (hS.inert_asgR (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR.done hR.avoid)
    · exact .inl (hL.inert hS hp')
    · exact hR.redexes.plug _ _ _ hp'
  | vp hL hR =>
    cases hp with
    | here => exact .inl hS.inc.inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact .inl (hS.inert_asgR hS.slot (fun hd => hL.done_q hd) hL.not_bitField hR.done hR.avoid)
      · exact .inl (hL.inert hS (.inl rfl) hp')
      · exact hR.redexes.plug _ _ _ hp'
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact .inl inert_val
  | pA =>
    cases hp with
    | here => exact .inl (inert_pendA (hS.slotM (.inr rfl)))
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
  | pI =>
    cases hp with
    | here => exact .inl hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
  | pIA =>
    cases hp with
    | here => exact .inl hS.inc.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact .inl (inert_pendA hS.slot)
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact .inl inert_val

theorem CF.plugRet {k r₀ x k' : RExpr} {M : Mem} (h : CF L a S g mb b k M) (hp : PlugRet k r₀ x k') :
    InertOrCall L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact .inl (inert_src (by intros; simp))
  | node hL hR =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact .inl (hS.inert_asgR (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR.done hR.avoid)
    · exact .inl (hL.inertRet hS hp')
    · exact hR.redexes.plugRet _ _ _ hp'
  | vp hL hR =>
    cases hp with
    | here => exact .inl hS.inc.inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact .inl (hS.inert_asgR hS.slot (fun hd => hL.done_q hd) hL.not_bitField hR.done hR.avoid)
      · exact .inl (hL.inertRet hS (.inl rfl) hp')
      · exact hR.redexes.plugRet _ _ _ hp'
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact .inl inert_val
  | pA =>
    cases hp with
    | here => exact .inl (inert_pendA (hS.slotM (.inr rfl)))
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
  | pI =>
    cases hp with
    | here => exact .inl hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
  | pIA =>
    cases hp with
    | here => exact .inl hS.inc.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact .inl (inert_pendA hS.slot)
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact .inl inert_val

/-- **The steps of `*(O + I) = g()`** other than the call. -/
theorem CF.step (hb : refBlock ⟨L, a⟩ g.r = some g.bf) {k r₀ x k' : RExpr} {M M' : Mem}
    (h : CF L a S g mb b k M) (hp : Plug k r₀ x k') (hi : Inert L a M r₀) (hred : Red ⟨L, a⟩ r₀ M x M') :
    CF L a S g mb b k' M' ∧ cW S.O S.lv g.E k' < cW S.O S.lv g.E k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.call (m := mb) .src), by simp [cW, dW, μ]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node _ kL kR _ hL hR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
      · obtain ⟨f₁, rfl, hf₁, rfl⟩ := hL.done_q hdone.1
        obtain rfl := hR.val_b hdone.2
        obtain ⟨f₂, hf₂, rfl⟩ := hR.done hdone.2
        rcases hS.red_asg (hS.slotM (.inr rfl)) rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [cW]⟩
        · exact ⟨.pA, by simp [cW]⟩
      · cases hred
        case pendLift i _ _ _ hk =>
          match i, hk with
          | 0, hk =>
            simp at hk; subst hk
            cases hL with
            | vp hv => exact ⟨by simpa using CF.vp hv hR, by simp [cW, dW]; omega⟩
            | vd hv => exact (hv.not_pend rfl).elim
          | 1, hk => simp at hk; subst hk; exact (hR.not_pend rfl).elim
        all_goals first
          | (simp_all [RExpr.done, compoundLhs]; done)
          | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
          | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
    · obtain ⟨hL', hw⟩ := hL.step hS hp' hred
      exact ⟨.node hL' hR, by simp [cW]; omega⟩
    · cases hR with
      | call hc =>
        obtain ⟨rfl, hc', hw⟩ := (hc.mem (M := M)).step hb rfl hp' hi hred
        exact ⟨.node hL (.call hc'), by simp [cW]; omega⟩
      | val => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @vp _ kL kR hL hR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.node (.vd hL) hR, by simp [cW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
        · obtain ⟨f₁, rfl, hf₁⟩ := hL.done_q hdone.1
          obtain rfl := hR.val_b hdone.2
          obtain ⟨f₂, hf₂, rfl⟩ := hR.done hdone.2
          rcases hS.red_asg hS.slot rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
          · exact ⟨.pI, by simp [cW]⟩
          · exact ⟨.pIA, by simp [cW]⟩
        · cases hred
          case pendLift i _ _ _ hk =>
            match i, hk with
            | 0, hk => simp at hk; subst hk; exact (hL.not_pend rfl).elim
            | 1, hk => simp at hk; subst hk; exact (hR.not_pend rfl).elim
          all_goals first
            | (simp_all [RExpr.done, compoundLhs]; done)
            | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
            | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
      · obtain ⟨rfl, hL', hw⟩ := hL.step hS (.inl rfl) hp' hred
        exact ⟨.vp hL' hR, by simp [cW]; omega⟩
      · cases hR with
        | call hc =>
          obtain ⟨rfl, hc', hw⟩ := (hc.mem (M := mb)).step hb rfl hp' hi hred
          exact ⟨.vp hL (.call hc'), by simp [cW]; omega⟩
        | val => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | pA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendA (hS.slotM (.inr rfl)) hred
      exact ⟨.done, by simp [cW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.incA.red_pend hred
      rw [hS.stores]
      exact ⟨.done, by simp [cW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pIA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.pA, by simp [cW]⟩
    | pend hp' =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendA hS.slot hred
        exact ⟨.pI, by simp [cW]⟩
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

/-- **The call's position**: a ready call in a form is `g()`'s, the
right operand, under `I`'s pending store or not. -/
theorem CF.call_pos {k x e' : RExpr} {M : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {kids : List RExpr} (h : CF L a S g mb b k M) (hp : Plug k (.op (.call fn args fty gen) ty kids) x e')
    (hd : ∀ kd ∈ kids, kd.done.isSome) :
    RExpr.op (.call fn args fty gen) ty kids = g.ready ∧ ∃ kL,
      (DF L a mb S kL M ∧ k = .op (.assign S.Lx g.E) S.ty [kL, g.ready] ∧
        e' = .op (.assign S.Lx g.E) S.ty [kL, x]) ∨
      (LV L a mb S kL ∧ M = mb ∧ k = .pend (S.iP L.target) (.op (.assign S.Lx g.E) S.ty [kL, g.ready]) ∧
        e' = .pend (S.iP L.target) (.op (.assign S.Lx g.E) S.ty [kL, x])) := by
  have hR : ∀ {b kR k'}, RF ⟨L, a⟩ g S.w b kR → Plug kR (.op (.call fn args fty gen) ty kids) x k' →
      RExpr.op (.call fn args fty gen) ty kids = g.ready ∧ kR = g.ready ∧ k' = x := by
    intro b kR k' hR hp'
    cases hR with
    | call hc =>
      obtain ⟨rfl, kas, hav, rfl⟩ := (hc.mem (M := mb)).call_pos rfl hp' hd
      cases hav
      rcases readyN_plug .nil hp' with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨he, rfl, rfl⟩
      · cases he
    | val => cases (plug_val hp').1
  cases h with
  | src => cases (plug_src hp).1
  | node hL hR' =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', rfl⟩
    · cases he
    · exact ((hL.inert hS hp').notCall _ _ _ _ _ _ rfl).elim
    · obtain ⟨he, rfl, rfl⟩ := hR hR' hp'
      exact ⟨he, _, .inl ⟨hL, rfl, rfl⟩⟩
  | vp hL hR' =>
    cases hp with
    | pend hp =>
      rcases plug_pair hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', rfl⟩
      · cases he
      · exact ((hL.inert hS (.inl rfl) hp').notCall _ _ _ _ _ _ rfl).elim
      · obtain ⟨he, rfl, rfl⟩ := hR hR' hp'
        exact ⟨he, _, .inr ⟨hL, rfl, rfl, rfl⟩⟩
  | done => cases (plug_val hp).1
  | pA => cases hp with
    | pend hp' => cases (plug_val hp').1
  | pI => cases hp with
    | pend hp' => cases (plug_val hp').1
  | pIA => cases hp with
    | pend hp' => cases hp' with
      | pend hp'' => cases (plug_val hp'').1

/-- **A step of a form not done**: a step of a redex, or the call ready. -/
theorem CF.progress {k : RExpr} {M : Mem} (h : CF L a S g mb b k M) (hd : k.done = none) :
    (∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false) ∨
      ∃ kL fp, k = .op (.assign S.Lx g.E) S.ty [.loc S.q fp, g.ready] ∧ DF L a mb S kL M := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact .inl ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node _ kL kR _ hL hR =>
    cases hdL : kL.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hL.exists hS hdL
      exact .inl ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨f₁, rfl, -, -⟩ := hL.done_q (by simp [hdL])
      cases hdR : kR.done with
      | none =>
        cases hR with
        | call hc =>
          rcases (hc.mem (M := M)).progress rfl with ⟨r₀, x', k', hp, hb, hred⟩ | ⟨kas, hav, rfl⟩
          · exact .inl ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
          · cases hav; exact .inr ⟨_, f₁, rfl, hL⟩
        | val => simp [RExpr.done] at hdR
      | some _ =>
        have hin : Inert L a M (.op (.assign S.Lx g.E) S.ty [.loc S.q f₁, kR]) :=
          hS.inert_asgR (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩) hL.not_bitField
            hR.done hR.avoid
        obtain ⟨r', M', hred⟩ := hin.slice
          ⟨by
            intro k hk; simp at hk
            rcases hk with rfl | rfl
            · rfl
            · rw [hdR]; rfl, by simp [NodeInSlice, Ast.Expr.ty, hS.ty.1, hS.acc]⟩
        exact .inl ⟨_, _, _, _, .here, hred, rfl⟩
  | vp => exact .inl ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd
  | pA =>
    obtain ⟨blk', hb', hok', -⟩ := hS.slotM (.inr rfl)
    exact .inl ⟨_, _, _, _, .here, .pendFire (by simpa [asgLPend] using hb') hok'.2.1, rfl⟩
  | pI =>
    obtain ⟨blk', hb', hok'⟩ := cellAt_of_cellVal hS.incA.cell
    exact .inl ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb') hok'.2.1, rfl⟩
  | pIA => exact .inl ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### The call of `g` -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop} {R : Mem → Mem → Prop}
  {bg : BlockId} {fty : FunType} {w : Val}

/-- **`CalleeSpecR.exec` for a call without arguments**: the call's
value has the empty footprint. -/
theorem CalleeSpecR.exec0 (hs : CalleeSpecR L E log a I R bg #[] fty [] w) {Q : State → Prop} {r : RExpr}
    {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} (hok : MemOK m) (hI : I m)
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty',
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' #[] fty gen') ty' [.val (.ptr (.blk bg 0 .whole)) []])
    (hk : ∀ fn gen ty e', Plug r (.op (.call fn #[] fty gen) ty [.val (.ptr (.blk bg 0 .whole)) []]) (.hole []) e' →
      (∃ e'', PlugRet e' (.hole []) (.val w []) e'') ∧
      ∀ M fp e'', R m M → MemOK M → PlugRet e' (.hole fp) (.val w fp.settleCall) e'' →
        Exec L E log Q (.expr e'' c k a stk M))
    {l : Option Event} {s : State} (hcs : CallStep L E log r c k a stk m l s) : l = none ∧ Exec L E log Q s := by
  have hint : CallsInternal L m r := by
    intro fn args fty' gen ty kids x e' p vs' fps b blk hp hv hn hb
    obtain ⟨fn', gen', ty', he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    simp [C.valsOf] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; subst hn
    exact hs.internal hok hI hb
  obtain ⟨rfl, fn, args, fty', gen, ty, kids, e', p, vs', fps, b, blk, u, sym, d, body, a', m', bs, hplug, hv, hn, hb,
    hkd, hdef, hbind, rfl⟩ := callStep_internal hint hcs
  refine ⟨rfl, ?_⟩
  obtain ⟨fn', gen', ty', he⟩ := hpos _ _ _ _ _ _ _ _ hplug (valsOf_done hv)
  cases he
  simp [C.valsOf] at hv
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  obtain ⟨⟨e'', hex⟩, hk'⟩ := hk _ _ _ _ (by simpa using hplug)
  exact hs.ret hok hI hb hkd hdef hbind ⟨[], e'', by simpa [Footprint.settleCall] using hex⟩ hk'
end

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {S : IAS} {g : GC}
  {I : Mem → Prop} {Rr : Mem → Mem → Prop} {G G₀ G₁ : Mem → Prop}

/-- **`*(O + I) = g()` evaluates silently** to `g`'s value `w`, with
`I`'s store made and `w`'s bytes written at `q`, over a base memory: from
`m₀`, one of the base memories before the call (`G₀`), all among the
base memories `G`, each meeting `IncAsg`'s premises (`IAS.OK`, the right
operand `R` there standing for the call's value) and sound before and
after `I`'s store, `I`'s store changing it (`hne`), with `O` and `I`'s
variable of the same values in all (`hag`); before the call, `g`'s
precondition `I` holds before and after `I`'s store (`hI`); `g` (`hs`)
returns `w` in a memory that is again a base memory, one after the call
(`G₁`), or `I`'s store over one, as the call was made before `I`'s store
or after it (`hR₀`, `hR₁`); the value written over a base memory after
the call. -/
theorem exec_asgIncCall [E.PreTrue] {m₀ : Mem} {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec)
    (hG : G₀ m₀) (hG₀ : ∀ mb, G₀ mb → G mb) (hG₁ : ∀ mb, G₁ mb → G mb)
    (hOK : ∀ mb, G mb → S.OK L a mb ∧ MemOK mb ∧ MemOK (S.mS L.target mb))
    (hI : ∀ mb, G₀ mb → I mb ∧ I (S.mS L.target mb))
    (hne : ∀ mb, G mb → S.mS L.target mb ≠ mb)
    (hag : ∀ mb mb', G mb → G mb' →
      (∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ mb' mb e₀) ∧ ∀ e₀, Sub e₀ S.lv → ValsAgree ⟨L, a⟩ mb' mb e₀)
    (hb : refBlock ⟨L, a⟩ g.r = some g.bf) (hs : CalleeSpecR L E log a I Rr g.bf #[] g.fty [] S.w)
    (hR₀ : ∀ mb M, G₀ mb → Rr mb M → MemOK M → G₁ M)
    (hR₁ : ∀ mb M, G₀ mb → Rr (S.mS L.target mb) M → MemOK M → ∃ mb', G₁ mb' ∧ M = S.mS L.target mb') :
    Exec L E log (fun st => ∃ mb fp, G₁ mb ∧
        st = .expr (.val S.w fp) ec k a stk (setMem (S.mS L.target mb) S.bo S.off S.bs))
      (.expr (.src (S.AC g)) ec k a stk m₀) := by
  have hmem : ∀ mb M, G₀ mb → S.InM L.target mb M → MemOK M ∧ I M := by
    rintro mb M hg (rfl | rfl)
    · exact ⟨(hOK _ (hG₀ _ hg)).2.1, (hI _ hg).1⟩
    · exact ⟨(hOK _ (hG₀ _ hg)).2.2, (hI _ hg).2⟩
  have hmemK : ∀ {mb M : Mem} {r kL x e' : RExpr}, G₀ mb → CF L a S g mb false r M →
      ((DF L a mb S kL M ∧ r = .op (.assign S.Lx g.E) S.ty [kL, g.ready] ∧
        e' = .op (.assign S.Lx g.E) S.ty [kL, x]) ∨
      (LV L a mb S kL ∧ M = mb ∧ r = .pend (S.iP L.target) (.op (.assign S.Lx g.E) S.ty [kL, g.ready]) ∧
        e' = .pend (S.iP L.target) (.op (.assign S.Lx g.E) S.ty [kL, x]))) → MemOK M ∧ I M := by
    intro mb M r kL x e' hg _ hk
    rcases hk with ⟨hL, -⟩ | ⟨-, rfl, -⟩
    · exact hmem mb M hg hL.inM
    · exact hmem _ _ hg (.inl rfl)
  -- The call made at a ready call: `b = false`, so the base memory is before the call.
  have hready : ∀ {mb M : Mem} {b : Bool} {r kL : RExpr}, CF L a S g mb b r M →
      (r = .op (.assign S.Lx g.E) S.ty [kL, g.ready] ∨
        r = .pend (S.iP L.target) (.op (.assign S.Lx g.E) S.ty [kL, g.ready])) → b = false := by
    intro mb M b r kL h hk
    cases h with
    | node _ hR => simp only [RExpr.op.injEq, reduceCtorEq, or_false, List.cons.injEq] at hk; rw [hk.2.2.2.1] at hR; exact hR.ready_b
    | vp _ hR => simp only [RExpr.pend.injEq, RExpr.op.injEq, reduceCtorEq, false_or, List.cons.injEq] at hk; rw [hk.2.2.2.2.1] at hR; exact hR.ready_b
    | _ => simp at hk
  refine exec_calls (fun M r => ∃ mb b, G mb ∧ CF L a S g mb b r M ∧ (b = false → G₀ mb) ∧ (b = true → G₁ mb))
    (cW S.O S.lv g.E) hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨m₀, false, hG₀ _ hG, .src, fun _ => hG, fun h => nomatch h⟩
  · rintro M r ⟨mb, b, hg, h, -, hb₁⟩ hd
    cases h with
    | done => exact .done ⟨mb, _, hb₁ rfl, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M r ⟨mb, b, hg, h, hb₀, hb₁⟩ hd
    have hS := (hOK mb hg).1
    refine ⟨fun _ _ _ hp => h.plug hS hp, fun _ _ _ hp => h.plugRet hS hp, h.nc, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd _
    obtain ⟨he, kL, hk⟩ := h.call_pos hS hp hkd
    have hbf : b = false := hready h (hk.imp (·.2.1) (·.2.2.1))
    subst hbf
    have hM := hmemK (hb₀ rfl) h hk
    rw [he] at hp
    obtain ⟨s, hs'⟩ := hs.step hM.1 hM.2 hp .nil
    exact ⟨none, s, hs'⟩
  · rintro M r ⟨mb, b, hg, h, hb₀, hb₁⟩ hd
    have hS := (hOK mb hg).1
    rcases h.progress hS hd with ⟨r₀, x, k', M', hp, hred, hbi⟩ | ⟨kL, fp, rfl, hL⟩
    · exact step_of_red h.nc hbi hp hred
    · have hbf : b = false := hready (kL := .loc S.q fp) h (.inl rfl)
      subst hbf
      have hM := hmem mb M (hb₀ rfl) hL.inM
      obtain ⟨s, hs'⟩ := hs.step hM.1 hM.2 (Plug.kid (n := .assign S.Lx g.E) (ty := S.ty)
        (kids := [.loc S.q fp, g.ready]) (i := 1) (r' := .hole []) rfl .here) .nil
      exact ⟨s, .call h.nc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList])⟩
  · rintro M r ⟨mb, b, hg, h, hb₀, hb₁⟩ hd r₀ x r' m' hp hi hred
    obtain ⟨h', hw⟩ := h.step (hOK mb hg).1 hb hp hi hred
    exact ⟨⟨mb, b, hg, h', hb₀, hb₁⟩, hw⟩
  · rintro M r ⟨mb, b, hg, h, hb₀, hb₁⟩ hd l s hcs
    have hS := (hOK mb hg).1
    obtain ⟨fn₀, args₀, fty₀, gen₀, ty₀, kids₀, y₀, e₀, hp₀, hkd₀, -⟩ := callStep_plug hcs
    obtain ⟨-, kL₀, hk₀⟩ := h.call_pos hS hp₀ hkd₀
    have hbf : b = false := hready h (hk₀.imp (·.2.1) (·.2.2.1))
    subst hbf
    have hg₀ := hb₀ rfl
    have hM := hmemK hg₀ h hk₀
    refine hs.exec0 hM.1 hM.2 (fun fn args fty' gen ty kids x e' hp hkd => ?_) (fun fn gen ty e' hp => ?_) hcs
    · obtain ⟨he, -⟩ := h.call_pos hS hp hkd
      exact ⟨_, _, _, he⟩
    · obtain ⟨-, kL, hk⟩ := h.call_pos hS hp (by simp [RExpr.done])
      rcases hk with ⟨hL, rfl, rfl⟩ | ⟨hL, rfl, rfl, rfl⟩
      · refine ⟨⟨_, .kid (i := 1) rfl .here⟩, fun M' fp e'' hR hok' hpr => ?_⟩
        rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨_, hpr₁, -⟩ | ⟨_, hpr₂, rfl⟩
        · cases he
        · exact (hL.not_plugRet_hole hpr₁).elim
        obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
        cases he
        refine .done (.inr ⟨M', _, rfl, ?_, by simp [cW, μ, μl]⟩)
        rcases hL.inM with rfl | rfl
        · have hg₁ := hR₀ _ _ hg₀ hR hok'
          obtain ⟨hO, hlv⟩ := hag _ _ hg (hG₁ _ hg₁)
          exact ⟨M', true, hG₁ _ hg₁, .node (hL.rebase0 hO hlv (hne _ hg) rfl) .val, (fun h => nomatch h), fun _ => hg₁⟩
        · obtain ⟨mb', hg₁, rfl⟩ := hR₁ _ _ hg₀ hR hok'
          obtain ⟨hO, -⟩ := hag _ _ hg (hG₁ _ hg₁)
          exact ⟨mb', true, hG₁ _ hg₁, .node (hL.rebase1 hO (hne _ hg) rfl) .val, (fun h => nomatch h), fun _ => hg₁⟩
      -- Unreachable in the semantics: with the increment's store pending (`incPend`, `rmw = true`),
      -- `RExpr.rmwOpen` blocks `Step.call`, so no call step starts from this form (C17 6.5.2.2p10).
      -- `exec0` asks every `CallStep` to be handled, so the case is discharged all the same.
      · refine ⟨⟨_, .pend (.kid (i := 1) rfl .here)⟩, fun M' fp e'' hR hok' hpr => ?_⟩
        cases hpr with
        | pend hpr =>
          rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨_, hpr₁, -⟩ | ⟨_, hpr₂, rfl⟩
          · cases he
          · exact (hL.not_plugRet_hole hpr₁).elim
          obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
          cases he
          have hg₁ := hR₀ _ _ hg₀ hR hok'
          obtain ⟨hO, -⟩ := hag _ _ hg (hG₁ _ hg₁)
          exact .done (.inr ⟨M', _, rfl, ⟨M', true, hG₁ _ hg₁, .vp (hL.rebase hO) .val, (fun h => nomatch h), fun _ => hg₁⟩,
            by simp [cW, μ, μl]⟩)
end

end VerifiedCC.Logic
