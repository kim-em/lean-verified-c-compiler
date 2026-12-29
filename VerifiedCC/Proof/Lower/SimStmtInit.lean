/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.SimStmtExpr

/-!
# Step lemmas: the initialisation of an automatic object

* `init_run`: the declaration `T x = …;` (C's `initS`, the target stays):
  the remaining steps are those of `x`'s slot, whose instance is `x`'s
  block (`StRAt.init`);
* `initNil_init`, `initStore_init`: the end of the steps (`initNil`), an
  initialiser (`initStore`, which starts its full expression);
* `zero_instr`: lowered initialisation code still to run (`StRAt.zero`,
  `ZeroRun`), as after C's `initV` of an explicit initialiser, its
  address calculation and `init` (`done_init`). It has a step, and every
  step keeps the run. (An omitted subobject's zeroing after C's
  `initZero` is the loop `StRAt.zeroS`, from `ZeroSubHAt`.)

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}
variable {bf : Bool}

theorem two_len_le : ∀ l : List InitStep, 2 * l.length ≤ sizeOf l
  | [] => by simp
  | a :: l => by
    have := two_len_le l
    have : 0 < sizeOf a := by cases a <;> simp <;> omega
    simp; omega

theorem cmeas_initS (x : String) (steps : Array InitStep) b ty k a stk m :
    CMeas (.stmt .null (.initRest b ty steps.toList k) a stk m) < CMeas (.stmt (.init x steps) k a stk m) := by
  rcases steps with ⟨l⟩
  have := two_len_le l
  simp [CMeas, kMeas]; omega

theorem offR_atoms {base : Expr .ptr} {off n co a n'} (h : OffR base off n co a n') : Atoms co := by
  cases h <;> rfl

theorem target_eq {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {P : Program} {X : SCtx} {body : FunctionBody}
    (hX : X.E = (funcCtx Target.x86_64_linux P body).E) : (srcL ps).target = X.E.T := by
  rw [hS.units.target, hX]; rfl

theorem comps_eq {P : Program} {X : SCtx} {a : C.Act} {a' : Lc.Act} (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) : (srcL ps).comps a.unit = X.E.P.composites := by
  rw [CStep.comps_of_unit hA.prog, hX]; rfl

theorem enums_eq {P : Program} {X : SCtx} {a : C.Act} {a' : Lc.Act} (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) : (srcL ps).enums a.unit = X.E.P.enums := by
  rw [CStep.enums_of_unit hA.prog, hX]; rfl

/-- **The declaration of an initialised object**: C finds its block, the
target runs the steps lowered for its slot. -/
theorem init_run {am : Bool} {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf EM ps us E n)
    {log i S K a' stk' m' x steps k a stk m l t' P X n₀ s lv sts n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hsl : X.E.slotOf x = some s) (hlv : X.vars.find? (·.name == x) = some lv) (hco : C.holdsComp lv.type.ty = false)
    (his : LowIsAt fl X s lv.type steps.toList n₀ sts n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (flatS (seqList sts) ++ L, B)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.init x steps) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.init x steps) k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt (.init x steps) k a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.init x steps) k a stk m, log) l t' := by
  obtain ⟨-, -, P₀, B₀, -, hg, hgk⟩ := hinv.sinv
  replace hgk := hgk.resolve_right (by rintro ⟨-, h⟩; cases h)
  obtain ⟨hx, ty, hty, -⟩ := hg.init
  obtain ⟨lv₀, hlv₀, -⟩ := Progress.varTy_localVar hty
  obtain ⟨b, -, hb⟩ := hgk.bound x hx
  have hlv' : a.localVar x = some lv := by rw [← hlv, hV]; rfl
  rw [hlv₀] at hlv'; cases hlv'
  have hslot : (a'.ctx us).slot s = some b := by
    show a'.slots s = some b
    rw [hA.slots x s (by rw [← hX]; exact hsl), hb]
  rw [flatS_seqList] at hc
  exact IH.via hS (.initS hb hlv₀ (.inl hco)) (by have := cmeas_initS x steps b lv.type k a stk m; omega)
    (.stmt hA hX hV (.init hslot his hk hc hm) hi hstk hd) hinv hbs hlr h

/-- **The end of the initialisation steps.** -/
theorem initNil_init {am : Bool} {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf EM ps us E n)
    {log i S K a' stk' m' b ty k a stk m l t' P X L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hk : LowKAt fl X k L B) (hc : cfg S K = (L, B)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt .null (.initRest b ty [] k) a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null (.initRest b ty [] k) a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt .null (.initRest b ty [] k) a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt .null (.initRest b ty [] k) a stk m, log) l t' :=
  IH.via hS .initNil (by simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega)
    (.stmt hA hX hV (.run (LowSAt.null (n := 0)) hk (by simpa [flatS] using hc) hm) hi hstk hd) hinv hbs hlr h

/-- The subobjects the initialiser's match admits (`initTy fl`: the
slice's scalar types with `volatile` admitted and, at `true`, `float`
and `double` with the qualifiers `flt?` admits, of default alignment) are
not structures or unions. -/
theorem initTy_notComp {es : Array EnumInfo} {fl : Bool} {q : QualType} (h : initTy es fl q = true) : ∀ c, q.ty ≠ .composite c := by
  have hv : (VerifiedCC.Frontend.Slice.QualType.sliceV? es q).isSome = true → ∀ c, q.ty ≠ .composite c := by
    intro h c hc
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    have hn : VerifiedCC.Frontend.Slice.QualType.sliceV? es q = none := sliceAt_comp (es := es) (vo := true) hc
    rw [hn] at hτ; cases hτ
  cases fl with
  | false => exact hv h
  | true =>
    simp only [initTy, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hv h
    · intro c hc
      obtain ⟨t, qs, w⟩ := q
      change t = _ at hc; subst hc
      simp [VerifiedCC.Frontend.Slice.QualType.flt?] at h

/-- A subobject type the typing initialises (`initTy`) is not atomic. -/
theorem notAtomic_of_initTy {es : Array EnumInfo} {fl : Bool} {q : QualType} (h : initTy es fl q = true) : q.ty.isAtomic = false := by
  cases fl
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    exact notAtomic_of_sliceAt (vo := true) hτ
  · simp only [initTy, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
      exact notAtomic_of_sliceAt (vo := true) hτ
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
      exact notAtomic_of_flt hk

/-- A type `initTy` admits at an initialisation's view
(`Frontend.Typed.atomView`) is admitted at its non-atomic view: at `false` the view is
the type, which is then not `_Atomic` (`notAtomic_of_initTy`). -/
theorem initTy_atomBase {es : Array EnumInfo} {fl x : Bool} {q : QualType}
    (h : initTy es fl (Frontend.Typed.atomView x q) = true) : initTy es fl (Frontend.Typed.atomBase q) = true := by
  cases x
  · simp only [Frontend.Typed.atomView, Bool.false_eq_true, ↓reduceIte] at h
    rwa [Frontend.Typed.atomBase, qual_nonAtomic (notAtomic_of_initTy h)]
  · simpa [Frontend.Typed.atomView] using h

/-- **An initialiser**: C starts its full expression, of the first
remaining step. -/
theorem initStore_init {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n)
    {log i S K a' stk' m' b ty path ex rest k a stk m l t' P X s n₀ off sty t al code v n₁ co addr n₂ sts n₃ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hb : (a'.ctx us).slot s = some b) (hsub : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty))
    (ht : styOf? X.E.P.enums X.E.T sty.ty.nonAtomic fl = some t) (hal : C.alignOf X.E.T X.E.P.enums sty.ty = some al)
    (hl : LowRAt X.E fl ex n₀ code (some ⟨t, v⟩) n₁) (ho : OffR (.slot s) off n₁ co addr n₂)
    (hav : (sty.ty.isAtomic && (sty.quals.volatile || C.volAbove X.E.P.composites ty path.toList)) = false)
    (his : LowIsAt fl X s ty rest n₂ sts n₃) (hk : LowKAt fl X k L B)
    (hc : cfg S K = ((seqList (code ++ co ++ [.instr (initInstr addr v al sty.quals.volatile)]) :: sts).flatMap flatS ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m) ≤ n)
    (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m, log) l t' := by
  have hat : Atoms (code ++ co ++ [.instr (initInstr addr v al sty.quals.volatile)]) :=
    ((lowR_atoms hl).append (offR_atoms ho)).append (.instr _)
  simp only [List.flatMap_cons, hat.seqList] at hc
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  have hsub' : C.subobject (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) ty path.toList = some (off, sty) := by
    rw [target_eq hS hX, comps_eq hA hX, enums_eq hA hX]; exact hsub
  have hsl : initTy X.E.P.enums fl (Frontend.Typed.atomBase sty) = true ∧
      C.inheritsVol X.E.P.composites ty path.toList sty = false := by
    obtain ⟨-, -, P₀, B₀, hP₀, -, hgk⟩ := hinv.sinv
    replace hgk := hgk.resolve_right (by rintro ⟨h, -⟩; cases h)
    have h₁ := (hgk.1 _ (List.mem_cons_self ..)).1
    simp only [Frontend.Typed.initStep] at h₁
    have hT : (Progress.ctxOf P₀ a).T = Target.x86_64_linux := rfl
    have hT' : X.E.T = Target.x86_64_linux := by rw [hX]; rfl
    have hPc : (Progress.ctxOf P₀ a).P.composites = X.E.P.composites := by
      rw [← comps_eq hA hX, CStep.comps_of_unit hP₀]; rfl
    have hPe : (Progress.ctxOf P₀ a).P.enums = X.E.P.enums := by
      rw [← enums_eq hA hX, CStep.enums_of_unit hP₀]; rfl
    cases fl <;>
    · simp only [hT, ← hT', hPc, hPe, hsub, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true] at h₁
      refine ⟨?_, by simpa using h₁.2⟩
      have h₂ := h₁.1.1.1.1
      first
        | exact initTy_atomBase (fl := false) (sliceV_isSome_of_sliceAt (vo := vo) h₂)
        | (simp only [Bool.or_eq_true] at h₂
           exact initTy_atomBase (fl := true) (by
             simp only [initTy, Bool.or_eq_true]; exact h₂.imp_left (sliceV_isSome_of_sliceAt (vo := vo))))
  obtain ⟨hsl, hinh⟩ := hsl
  have hav' : sty.ty.isAtomic = true → sty.quals.volatile = false := fun h => by simp_all
  have hiv : C.inheritVol ((srcL ps).comps a.unit) ty path.toList sty = sty := by
    rw [comps_eq hA hX]; exact C.inheritVol_of hinh
  refine start_stay F hS hcall IH ?hstep hA hX hV
    (by rw [h1, h2]; simpa using StartAt.init hb hsub ht hal hl ho his hk hsl hav') hm hi hstk hd ?_ hinv hbs hlr h
  case hstep => exact hiv ▸ C.Step.initStore hsub'
  simp only [CMeas, cMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega

/-- **A lowered zero store still to run** after C's zero
initialisation: it has a step, which keeps the run; C does not step. -/
theorem zero_instr {EM : EMatch} {log i S K a' stk' m' b ty steps k a stk m l t' P X s n₀ sts n₁ L B ins rest}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hb : (a'.ctx us).slot s = some b) (his : LowIsAt fl X s ty steps n₀ sts n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = ((.instr ins :: rest) ++ sts.flatMap flatS ++ L, B))
    (hz : ZeroRun (a'.ctx us) a'.temps m' (.instr ins :: rest) m) (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (hr : ActRes a'.fn S K) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt .null (.initRest b ty steps k) a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn (by simpa using hc)
  cases hz with
  | step hnc hva hat hex hall =>
    cases h with
    | instr hst =>
      refine reach_stay (.stmt (i := meas .skip K) (hA.temps _ (hA.stepStk_resTemp hr (Lc.Step.instr (E := E) (log := log) (stk := stk') hst))) hX hV
        (.zero hb his hk (by rw [cfg_skip, hK]; simp) (hall _ _ hst)) (Nat.le_refl _) hstk hd) ?_
      have : meas .skip K < meas (.instr ins) K := by simp [meas, stSize]
      omega
    | instrUB _ _ hno => exact absurd hex hno
    | vaArgPlacedUB hv => rw [hva] at hv; cases hv
    | call hc' => cases hc' <;> simp [Cfg.isCall] at hnc
    | callUB hc' => rw [hnc] at hc'; cases hc'
    | vol hs => obtain ⟨_, _, hs'⟩ := hex; exact absurd (VolInstrStep.isVol hs) (by rw [InstrStep.isVol hs']; decide)
    | volUB hv => obtain ⟨_, _, hs'⟩ := hex; rw [InstrStep.isVol hs'] at hv; cases hv
    | atomVol hs => rw [hs.isAtomic] at hat; cases hat

end VerifiedCC.Proof.Lower
