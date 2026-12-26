/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Rules
import TrackerTheorems.Logic.IncCall1
import TrackerTheorems.VCG.Attr

/-!
# `O[I] op R`, `I` an increment, `R` a pure operand

nauty's `cheapautom` tests `ptn[++i] > level`: a comparison whose left
operand reads the object `*(O + I)` (`ptn[++i]`, C17 6.5.2.1p2), `I` a
prefix or postfix `++`/`--` on an integer variable, and whose right
operand `R` is pure. The read of `*(O + I)` is `IncCall1`'s (`LF`, over
`IncAsg`'s `*(O + I)`, `DF`), with its premises those of a read
(`IAS.PtrOK`, `LdC.OK`); `R` is evaluated in the memory before or after
`I`'s store, its reads avoiding `I`'s variable (`LoadsAvoid`) and its
values agreeing in both (`ValsAgree`), as in `IncCmpV`. `I`'s store, made
at once or deferred, may stay pending past the comparison
(`Red.pendLift`).

The forms of the comparison (`XC`): the source; the node over the read's
forms and `R`'s; the node under `I`'s pending store, the read's forms
under it (`LF0`); the comparison's value under the store; the value, the
store made. Every execution reaches the comparison of the element read
with `R`'s value, the store made (`exec_cmpIdx`), in the form
`reach_exprInv` takes (`XC.inM`, `XC.step_exists`, `XC.stepS`).

Over the frame, `vcg_whileIdx` is the test of `while (p[++i] op R)` for
an integer slot `i`, a pointer `p` (any pure `O`) to an array of
integers outside the frame (`IntsAt`) and an element index.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The comparison over the read: `op`, its kind, the right operand `R`
and its value `y`, and the node's type and position. -/
structure IdxCmp where
  o : CmpOp
  kc : CmpKind
  R : Ast.Expr
  fe : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  y : Int

namespace IdxCmp
variable (S : IAS) (D : LdC) (C : IdxCmp)

/-- `*(O + I) op R`. -/
abbrev E : Ast.Expr := .mk (.cmp C.o C.kc (D.Lc S) C.R C.fe) C.ty C.cat C.loc
/-- The comparison's node. -/
abbrev nC : ExprNode := .cmp C.o C.kc (D.Lc S) C.R C.fe
/-- The comparison's value, the element read being `c`. -/
abbrev z (c : Int) : Int := cmpRes C.o c C.y

end IdxCmp

/-- The premises of the comparison: an integer comparison, `R`'s value
`y`, its values agreeing after `I`'s store, its reads avoiding `I`'s
variable. -/
structure IdxCmp.OK (L : Linked) (a : Act) (m : Mem) (S : IAS) (C : IdxCmp) : Prop where
  kc : cmpIsInt C.kc
  rv : pureVal ⟨L, a⟩ m C.R = some C.y
  agR : ∀ e₀, Sub e₀ C.R → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  avR : LoadsAvoid ⟨L, a⟩ m S.bx C.R

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : IAS) (D : LdC) (C : IdxCmp) (c : Int)

/-- The forms of `*(O + I) op R`, in the memory before `I`'s store or after it. -/
inductive XC : RExpr → Mem → Prop
  | src : XC (.src (C.E S D)) m
  | node {kA kR M} : LF L a m S D c kA M → PE ⟨L, a⟩ m C.R kR → TAvoid S.bx kR →
      XC (.op (C.nC S D) C.ty [kA, kR]) M
  | lift {kA kR} : LF0 L a m S D c kA → PE ⟨L, a⟩ m C.R kR → TAvoid S.bx kR →
      XC (.pend (S.iP L.target) (.op (C.nC S D) C.ty [kA, kR])) m
  | pval {fp} : XC (.pend (S.iP L.target) (.val (.int (C.z c)) fp)) m
  | done {fp} : XC (.val (.int (C.z c)) fp) (S.mS L.target m)

end

/-- The work left. -/
def xcW (O lv R : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (2 * (2 * (ew O + 2 * (ew lv + 3) + 3) + 2) + 2) + ew R + 4
  | .op _ _ [kA, kR] => 2 * lW O lv kA + W kR + 3
  | .pend _ (.op _ _ [kA, kR]) => 2 * lW O lv kA + W kR + 4
  | .pend _ _ => 1
  | _ => 0

/-! ### The read's forms -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {c : Int}

theorem _root_.VerifiedCC.Logic.LF0.wat {k : RExpr} (h : LF0 L a m S D c k) : WAt S.bx k.touched := by
  cases h with
  | node hv => simpa [RExpr.touched, touchedList] using hv.wat
  | val hf => simpa [RExpr.touched] using hf

theorem _root_.VerifiedCC.Logic.LF.wat {k : RExpr} {M : Mem} (h : LF L a m S D c k M) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hd => simpa [RExpr.touched, touchedList] using hd.wat
  | vd hf => simpa [RExpr.touched] using hf
  | vp hk => simpa [RExpr.touched] using hk.wat

theorem _root_.VerifiedCC.Logic.LF.inM {k : RExpr} {M : Mem} (h : LF L a m S D c k M) : S.InM L.target m M := by
  cases h with
  | src => exact .inl rfl
  | node hd => exact hd.inM
  | vd => exact .inr rfl
  | vp => exact .inl rfl

theorem _root_.VerifiedCC.Logic.LF0.done {k : RExpr} (h : LF0 L a m S D c k) {v : Val} {fp : Footprint} (he : k = .val v fp) :
    v = .int c := by
  cases h <;> cases he; rfl

end

/-! ### Steps -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {C : IdxCmp} {c : Int}
  {n : Nat} {sg : Bool} {al : Nat} {kC kA : IntKind}

theorem IdxCmp.OK.agM (hC : C.OK L a m S) {M : Mem} (hM : S.InM L.target m M) :
    ∀ e₀, Sub e₀ C.R → ValsAgree ⟨L, a⟩ M m e₀ := by
  rcases hM with rfl | rfl
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hC.agR

/-- The value of `R`, once done. -/
theorem IdxCmp.OK.r_done (hC : C.OK L a m S) {kR : RExpr} (hR : PE ⟨L, a⟩ m C.R kR) {fp : Footprint}
    (hd : kR.done = some fp) : kR = .val (.int C.y) fp ∧ Reads fp := by
  obtain ⟨v, f, hv, hf, rfl⟩ := hR.done_val (by simp [hd]) (by simp [hC.rv])
  rw [hC.rv] at hv; cases hv
  simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem IdxCmp.OK.good (hC : C.OK L a m S) : Good ⟨L, a⟩ m C.R := .inl (by simp [hC.rv])

theorem nc_pairX {kA kR : RExpr} (hA : WAt S.bx kA.touched) (hR : PE ⟨L, a⟩ m C.R kR) (ha : TAvoid S.bx kR) :
    ¬ KidsConflict (unseqKids (C.nC S D) [kA, kR]) := by
  obtain ⟨h₁, h₂⟩ := hR.not_conflict ha hA
  exact not_kidsConflict_pair h₂ h₁

theorem XC.nc {k : RExpr} {M : Mem} (h : XC L a m S D C c k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hA hR ha => exact not_exprConflict_two hA.nc hR.not_exprConflict (nc_pairX hA.wat hR ha)
  | lift hA hR ha =>
    exact not_exprConflict_pend' (not_exprConflict_two hA.nc hR.not_exprConflict (nc_pairX hA.wat hR ha))
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

/-- **The memories of the forms**: before `I`'s store or after it. -/
theorem XC.inM {k : RExpr} {M : Mem} (h : XC L a m S D C c k M) : S.InM L.target m M := by
  cases h with
  | node hA => exact hA.inM
  | done => exact .inr rfl
  | _ => exact .inl rfl

variable (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA) (hC : C.OK L a m S)
include hS hD hC

omit hS hD in
theorem inert_nodeX {M : Mem} {kA kR : RExpr} (hA : ∀ f, kA.done = some f → kA = .val (.int c) f)
    (hAw : WAt S.bx kA.touched) (hR : PE ⟨L, a⟩ m C.R kR) (ha : TAvoid S.bx kR) :
    Inert L a M (.op (C.nC S D) C.ty [kA, kR]) :=
  inert_cmpV hC.kc fun f₁ f₂ hd₁ hd₂ => by
    obtain ⟨rfl, -⟩ := hC.r_done hR hd₂
    obtain rfl := hA _ hd₁
    obtain ⟨h₁, h₂⟩ := hR.not_conflict ha hAw
    exact ⟨_, _, rfl, rfl, noConflict_pair h₂ h₁⟩

omit hS hD hC in
theorem _root_.VerifiedCC.Logic.LF.vals {k : RExpr} {M : Mem} (h : LF L a m S D c k M) :
    ∀ f, k.done = some f → k = .val (.int c) f := by
  intro f hd
  cases h with
  | vd => simp [RExpr.done] at hd; subst hd; rfl
  | _ => simp [RExpr.done] at hd

omit hS hD hC in
theorem _root_.VerifiedCC.Logic.LF0.vals {k : RExpr} (h : LF0 L a m S D c k) :
    ∀ f, k.done = some f → k = .val (.int c) f := by
  intro f hd
  cases h with
  | val => simp [RExpr.done] at hd; subst hd; rfl
  | _ => simp [RExpr.done] at hd

theorem XC.inert {k r₀ x k' : RExpr} {M : Mem} (h : XC L a m S D C c k M) (hp : Plug k r₀ x k') :
    Inert L a M r₀ := by
  have hag := hC.agM h.inM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hA hR ha =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_nodeX hC hA.vals hA.wat hR ha
    · exact hA.inert hS hD hp'
    · exact hR.inert_agree hag hp'
  | lift hA hR ha =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact inert_nodeX hC hA.vals hA.wat hR ha
      · exact hA.inert hS hD (.inl rfl) hp'
      · exact hR.inert_agree hag hp'
  | pval =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem XC.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : XC L a m S D C c k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  have hag := hC.agM h.inM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hA hR ha =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_nodeX hC hA.vals hA.wat hR ha
    · exact hA.inertRet hS hD hp'
    · exact hR.inertRet_agree hag hp'
  | lift hA hR ha =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact inert_nodeX hC hA.vals hA.wat hR ha
      · exact hA.inertRet hS hD (.inl rfl) hp'
      · exact hR.inertRet_agree hag hp'
  | pval =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The steps of `*(O + I) op R`.** -/
theorem XC.step {k r₀ x k' : RExpr} {M M' : Mem} (h : XC L a m S D C c k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : XC L a m S D C c k' M' ∧ xcW S.O S.lv C.R k' < xcW S.O S.lv C.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.src hC.good) TAvoid.src, by simp [xcW, lW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kA kR M₁ hA hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · cases hdA : kA.done with
      | none =>
        obtain ⟨st, e', rfl, rfl, rfl⟩ :=
          red_cmpNode hC.kc hdA (fun _ _ he => by subst he; exact hR.not_pend) hred
        cases hA with
        | vp hk => exact ⟨.lift hk hR htR, by simp [xcW, lW]; omega⟩
      | some fA =>
        cases kA with
        | val v fp =>
          obtain ⟨rfl, rfl⟩ := hA.done rfl
          obtain ⟨rfl, y, fR, rfl, rfl⟩ :=
            red_cmpV hC.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
          obtain ⟨he, -⟩ := hC.r_done hR rfl
          cases he
          exact ⟨.done, by simp [xcW]⟩
        | _ => cases hA <;> simp [RExpr.done] at hdA
    · obtain ⟨hA', hw⟩ := hA.step hS hD hp' hred
      exact ⟨.node hA' hR htR, by simp [xcW]; omega⟩
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hC.agM hA.inM) hC.avR htR hp' hred
      exact ⟨.node hA hR' htR', by simp [xcW]; omega⟩
  | @lift kA kR hA hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.node hA.lift hR htR, by simp [xcW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · cases hdA : kA.done with
        | none =>
          obtain ⟨st, e', rfl, -, -⟩ :=
            red_cmpNode hC.kc hdA (fun _ _ he => by subst he; exact hR.not_pend) hred
          exact (hA.not_pend rfl).elim
        | some fA =>
          cases kA with
          | val v fp =>
            obtain ⟨rfl⟩ := hA.done rfl
            obtain ⟨rfl, y, fR, rfl, rfl⟩ :=
              red_cmpV hC.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
            obtain ⟨he, -⟩ := hC.r_done hR rfl
            cases he
            exact ⟨.pval, by simp [xcW]⟩
          | _ => cases hA <;> simp [RExpr.done] at hdA
      · obtain ⟨rfl, hA', hw⟩ := hA.step hS hD hp' hred
        exact ⟨.lift hA' hR htR, by simp [xcW]; omega⟩
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hC.avR htR hp' hred
        exact ⟨.lift hA hR' htR', by simp [xcW]; omega⟩
  | pval =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.done, by simp [xcW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem XC.exists {k : RExpr} {M : Mem} (h : XC L a m S D C c k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kA kR M₁ hA hR htR =>
    cases hdA : kA.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hA.exists hS hD hdA
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some fA =>
      have hR' := hR.agree (hC.agM hA.inM)
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hR' hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some f =>
        cases kA with
        | val v fp =>
          obtain ⟨rfl, -⟩ := hA.done rfl
          obtain ⟨rfl, -⟩ := hC.r_done hR hdR
          obtain ⟨h₁, h₂⟩ := hR.not_conflict htR hA.wat
          exact ⟨_, _, _, _, .here, .cmpInt hC.kc (noConflict_pair h₂ h₁), rfl⟩
        | _ => cases hA <;> simp [RExpr.done] at hdA
  | lift => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | pval => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! ### The evaluation -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {S : IAS} {D : LdC} {C : IdxCmp}
  {c : Int} {n : Nat} {sg : Bool} {al : Nat} {kC kA : IntKind}
  (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA) (hC : C.OK L a m S)
include hS hD hC

/-- **A form not done has a silent step** (`reach_exprInv`'s `hex`). -/
theorem XC.step_exists {ec : ExprCont} {k : Cont} {stk : List Frame} {r : RExpr} {M : Mem}
    (h : XC L a m S D C c r M) (hd : r.done = none) : ∃ s, Step L E log (.expr r ec k a stk M) none s := by
  obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hD hC hd
  exact step_of_red h.nc hb hp hred

/-- **The steps of a form not done** (`reach_exprInv`'s `hstep`): silent,
to a form with less work left. -/
theorem XC.stepS {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) {r : RExpr} {M : Mem}
    (h : XC L a m S D C c r M) (hd : r.done = none) {l : Option Event} {s : State}
    (hs : Step L E log (.expr r ec k a stk M) l s) :
    l = none ∧ ∃ r' M', s = .expr r' ec k a stk M' ∧ XC L a m S D C c r' M' ∧
      xcW S.O S.lv C.R r' < xcW S.O S.lv C.R r := by
  obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hD hC hp)
    (fun _ _ _ hp => h.inertRet hS hD hC hp) h.nc hd hc hs
  obtain ⟨h', hw'⟩ := h.step hS hD hC hp hred
  exact ⟨rfl, r', M', rfl, h', hw'⟩

/-- **`*(O + I) op R` evaluates silently** to the comparison of the element
read, `c`, with `R`'s value, `I`'s store made. -/
theorem exec_cmpIdx {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (C.z c)) fp) ec k a stk (S.mS L.target m))
      (.expr (.src (C.E S D)) ec k a stk m) := by
  suffices key : ∀ r M, XC L a m S D C c r M →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (C.z c)) fp) ec k a stk (S.mS L.target m))
        (.expr r ec k a stk M) from key _ _ .src
  intro r
  induction hw : xcW S.O S.lv C.R r using Nat.strongRecOn generalizing r with
  | ind w ih =>
    intro M h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (h.step_exists hS hD hC hd) (fun l st hs => (h.stepS hS hD hC hc hd hs).1) ?_
      intro st hs
      obtain ⟨-, r', M', rfl, h', hw'⟩ := h.stepS hS hD hC hc hd hs
      exact ih _ (hw ▸ hw') r' rfl M' h'

variable {Q : State → Prop}

/-- **A `while` loop's test on `*(O + I) op R`**, split on its value; the
loop goes on with `I`'s store made. -/
theorem exec_whileIdx {body : Stmt} {kk : Cont} {stk : List Frame}
    (ht : C.z c ≠ 0 → Exec L E log Q (.stmt body (.loopWhile (C.E S D) body kk) a stk (S.mS L.target m)))
    (hf : C.z c = 0 → Exec L E log Q (.stmt .null kk a stk (S.mS L.target m))) :
    Exec L E log Q (.stmt (.while (C.E S D) body) kk a stk m) := by
  refine only_whileS.exec <| (exec_cmpIdx hS hD hC notAsm_whileCond).bind ?_
  rintro _ ⟨fp, rfl⟩
  refine only_whileV.exec ?_
  by_cases hx : C.z c = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

end

/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {m₀ : Mem} {A : Act}
  {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame}

/-- **`while (O[I] op R) body`**, `O`'s value fixed (`PtrFixed`: the
literal pointer, or a `malloc` pointer whose choice is made), for `I` a `++`/`--` of an integer slot
`x`, `O` a pure pointer to byte `off` of a block outside the frame holding
`len` integers of `ne` bytes from there (`IntsAt`), `I`'s value an
element's index, and `R` pure, both reading neither `x`'s block nor
changing value with its store. The loop goes on with `x` updated. -/
theorem vcg_whileIdxF (hF : Fr L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} {p : Ptr} (hO : ptrVal ⟨L, A⟩ M O = some p) (hfx : PtrFixed M p bo off)
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {body : Stmt}
    (ht : cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      Exec L E log Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M'))
    (hf : cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      Exec L E log Q (.stmt .null kk A stk M')) :
    Exec L E log Q (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M) := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at ht hf
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hAr
  have hle : ne * k + ne ≤ ne * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl'
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hS : S.PtrOK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := ⟨p, hO, hfx⟩
      add := by
        show addPtr M _ ((if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * ne) = _
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk, show ((k : Int) * (ne : Int)) = ((ne * k : Nat) : Int) by
          push_cast; rw [Int.mul_comm]]
        exact addPtr_of_le (off := off) hb hal hobj (by omega)
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact exec_whileIdx (S := S) (D := D) (C := C) hS hD hC (fun hz => ht hz _ hF') (fun hz => hf hz _ hF')

/-- **`while (O[I] op R) body`** for `I` a `++`/`--` of an integer slot
`x`, `O` a pure pointer to byte `off` of a block outside the frame holding
`len` integers of `ne` bytes from there (`IntsAt`), `I`'s value an
element's index, and `R` pure, both reading neither `x`'s block nor
changing value with its store. The loop goes on with `x` updated. -/
theorem vcg_whileIdx (hF : Fr L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} (hO : ptrVal ⟨L, A⟩ M O = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {body : Stmt}
    (ht : cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      Exec L E log Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M'))
    (hf : cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      Exec L E log Q (.stmt .null kk A stk M')) :
    Exec L E log Q (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M) :=
  vcg_whileIdxF hF hl hlay hv hlo hkl hct hkd har hO (.blk _ _) hagO havO hAr hne h0 hlt htL htv hacc hvol htC hkc hR
    hag hav hw ht hf

end

attribute [c_enter_rule] vcg_whileIdx

end VerifiedCC.Logic.VCG
