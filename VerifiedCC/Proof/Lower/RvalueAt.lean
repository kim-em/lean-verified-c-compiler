/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.LowRTy
import VerifiedCC.Proof.Lower.CodeInv

/-!
# The lowering of `Typed` expressions succeeds, with or without the floats slice

The floats slice's lemmas (`nodeF_*`, at `true`), one per form of
`Typed.nodeF`, the call's (`node_call`, `list_cons`, at either flag) and
the mutual induction over expressions (`rvalue_ok`, `node_ok`,
`lvalue_succ`, `args_succ`, `list_succ`), at either value of the
lowering's flag (`node_ok` takes the `nodeF_*` lemmas once the flag is
`true`): in a lowering
context compatible with the typing context (`Compat`), lowering an
expression with the typing facts of `Typed` (with the same flag)
succeeds from every state with `OutOk` and keeps it (`Succ`). The
wrappers `rvalue_succ` and `rvalue_succT` add the result's type: when
the expression's type is in the slice, a value of its lowered type
(`ValOk`) and, with the flag, when it is floating, a value of its
floating type (`FltOk`); for a `void` expression both hold of any
result.

A node's lemma here proves only that its lowering succeeds; the type of
the result comes from the lowered code's description (`rvalue_inv`,
`LowRAt`) and `lowR_valOkAt`, `lowR_valOkTAt` (`succ_typed`). The forms of
`Typed.node'` but the call are `Rvalue.lean`'s, at either flag.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

variable {X : ECtx} {Y : Typed.Ctx} {fl vo am bf : Bool}

/-! ### Floating types on x86-64 -/

/-- The lowered format of a floating type of the slice (`C.fltFmt` on
x86-64). -/
def fmtOf : FloatKind → C.FFmt
  | .float => .f32
  | _ => .f64

theorem flt?_kind {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    k = .float ∨ k = .double := by
  obtain ⟨t, qs, w⟩ := q
  unfold Slice.QualType.flt? at h
  split at h <;> (try split at h) <;> simp_all

/-- A floating type of the slice: its lowered type, that its alignment
lookup succeeds, and the formats of its arithmetic and comparison
kinds. -/
theorem flt_sty {es : Array EnumInfo} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    styOf? es Target.x86_64_linux q.ty true = some (.flt (fmtOf k)) ∧ (C.alignOf Target.x86_64_linux es q.ty).isSome ∧
      (∀ ak, Typed.fltArithOk ak (some k) = true → C.arithFltOf Target.x86_64_linux ak = some (fmtOf k)) ∧
      (∀ ck, Typed.fltCmpOk ck (some k) = true → C.cmpFltOf Target.x86_64_linux ck = some (fmtOf k)) := by
  rw [flt?_ty h]
  rcases flt?_kind h with rfl | rfl <;>
  · refine ⟨rfl, rfl, fun ak hak => ?_, fun ck hck => ?_⟩
    · cases ak <;> simp only [Typed.fltArithOk] at hak <;> first | rfl | cases hak
    · cases ck <;> simp only [Typed.fltCmpOk] at hck <;> first | rfl | cases hck

theorem succ_styOfF {es : Array EnumInfo} {T : Target} (hT : T = Target.x86_64_linux) {q : QualType} {k : FloatKind}
    (h : Slice.QualType.flt? q = some k) : Succ (styOf es T q true) (· = .flt (fmtOf k)) := by
  subst hT; unfold styOf; rw [(flt_sty h).1]; exact Succ.pure rfl

theorem succ_alignOfF {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} (hT : T = Target.x86_64_linux) {q : QualType} {k : FloatKind}
    (h : Slice.QualType.flt? q = some k) : Succ (alignOfQ T es q) (fun _ => True) := by
  subst hT; unfold alignOfQ
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (flt_sty (es := es) h).2.1
  rw [ha]; exact Succ.pure trivial

theorem succ_checkFltKind {T : Target} (hT : T = Target.x86_64_linux) {ak : ArithKind} {k : FloatKind}
    {q : QualType} (hq : Slice.QualType.flt? q = some k) (h : Typed.fltArithOk ak (some k) = true) :
    Succ (checkFltKind T ak (fmtOf k)) (fun _ => True) := by
  subst hT; unfold checkFltKind; simp only [(flt_sty (es := #[]) hq).2.2.1 ak h, ↓reduceIte]; exact Succ.pure trivial

theorem isFlt_of {e : Ast.Expr} (h : Typed.isFlt e = true) : ∃ k, Slice.QualType.flt? e.ty = some k :=
  Option.isSome_iff_exists.mp h

theorem fltOf_eq {a b : Ast.Expr} (h : (Typed.fltOf b == Typed.fltOf a) = true) :
    Slice.QualType.flt? b.ty = Slice.QualType.flt? a.ty :=
  fltKind_beq.mp h

/-- With the flag, `condOf` generates its code for every `AExpr` type
(`ftruth` for a floating one): the lowering succeeds, whatever the
value's contents at run time. -/
theorem succ_condOfT (v : AExpr) : Succ (condOf v true) (fun _ => True) := by
  obtain ⟨t, e⟩ := v
  cases t <;> unfold condOf
  all_goals first
    | exact Succ.pure trivial
    | exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem succ_truthIntoT (x : Temp .cint) (v : AExpr) : Succ (truthInto x v true) (fun _ => True) := by
  obtain ⟨t, e⟩ := v
  cases t <;> exact succ_emitI _

/-- A conversion involving a floating type (`fltConvFresh`) from an
integer or floating value to an integer or floating type, one of them
floating. -/
theorem succ_fltConvFresh {v : AExpr} {t : Sty}
    (h : (IsIntSty v.1 ∧ ∃ f, t = .flt f) ∨ ((∃ f, v.1 = .flt f) ∧ (IsIntSty t ∨ ∃ f, t = .flt f))) :
    Succ (fltConvFresh t v) (fun r => r.1 = t) := by
  obtain ⟨tv, x⟩ := v
  rcases h with ⟨⟨w, s, h⟩, f, rfl⟩ | ⟨⟨f, h⟩, ⟨w, s, rfl⟩ | ⟨f', rfl⟩⟩ <;> simp only at h <;> subst h <;>
    unfold fltConvFresh
  · exact succ_setFresh _
  · exact succ_setFresh _
  · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure rfl

/-! ### The induction hypotheses with the flag -/

/-- The result of a lowered expression of type `ty`, with the floats
slice: a value of its slice type's lowered type when `ty` is in the
slice (`slice?`), and of its floating type's when `flt?` recognises
`ty`. -/
abbrev ValOkT (es : Array EnumInfo) (vo : Bool) (ty : QualType) (r : Option AExpr) : Prop := ValOkAt es vo ty r ∧ FltOk es ty r

/-- The induction hypothesis for an operand, with the flag. -/
abbrev IHT (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) (vo : Bool) (am : Bool := false) (bf : Bool := false) : Prop :=
  Typed.expr Y e true false vo am bf = true → Succ (rvalue X e true) (ValOkT Y.P.enums vo e.ty)

/-- **A successful lowering's result has its type** (`lowR_valOkAt`,
`lowR_valOkTAt`): a value of the lowered type when the expression's type
is in the slice (`slice?`) or, with the flag, floating (`flt?`); for a
`void` expression both predicates hold of any result, `none` included. -/
theorem succ_typed (hc : Compat X Y) {e : Ast.Expr} (he : Typed.expr Y e fl false vo am bf = true)
    (h : Succ (rvalue X e fl) (fun _ => True)) :
    Succ (rvalue X e fl) (fun r => ValOkAt Y.P.enums vo e.ty r ∧ (fl = true → FltOk Y.P.enums e.ty r)) := by
  intro s hs
  obtain ⟨r, s', hr, hs', -⟩ := h s hs
  obtain ⟨code, -, hl⟩ := rvalue_inv (X := X) (fl := fl) e s r s' hr
  cases fl
  · exact ⟨r, s', hr, hs', lowR_valOkAt hc.T hc.enums e hl he, nofun⟩
  · obtain ⟨h1, h2⟩ := lowR_valOkTAt hc.T hc.enums e hl he
    exact ⟨r, s', hr, hs', h1, fun _ => h2⟩

theorem ih_of (hc : Compat X Y) {e : Ast.Expr}
    (h : Typed.expr Y e fl false vo am bf = true → Succ (rvalue X e fl) (fun _ => True)) : IH X Y e fl vo am bf :=
  fun he => Succ.mono (succ_typed hc he (h he)) fun _ h => h.1

theorem ihT_of (hc : Compat X Y) {e : Ast.Expr}
    (h : Typed.expr Y e true false vo am bf = true → Succ (rvalue X e true) (fun _ => True)) : IHT X Y e vo am bf :=
  fun he => Succ.mono (succ_typed hc he (h he)) fun _ h => ⟨h.1, h.2 rfl⟩

/-- An operand of floating type `k` has a value of its lowered format. -/
theorem Succ.bindF {es : Array EnumInfo} {β : Type} {x : LM (Option AExpr)} {ty : QualType} {k : FloatKind} (hx : Succ x (ValOkT es vo ty))
    (hk : Slice.QualType.flt? ty = some k) {f : AExpr → LM β} {P : β → Prop}
    (hf : ∀ e : Expr (.flt (fmtOf k)), Succ (f ⟨.flt (fmtOf k), e⟩) P) :
    Succ (x >>= fun r => needVal r >>= f) P :=
  Succ.bind hx fun r hr => by
    obtain ⟨⟨t, e⟩, rfl, hv⟩ := hr.2 k hk
    rw [(flt_sty hk).1] at hv; cases hv
    exact Succ.bind (succ_needVal rfl) fun _ h => h ▸ hf e

/-- An operand of slice type `τ` has a value of type `sty τ`. -/
theorem Succ.bindS {es : Array EnumInfo} {β : Type} {x : LM (Option AExpr)} {ty : QualType} {τ : Ty} (hx : Succ x (ValOkT es vo ty))
    (hτ : Slice.QualType.sliceAt? es vo ty = some τ) {f : AExpr → LM β} {P : β → Prop}
    (hf : ∀ e : Expr (sty τ), Succ (f ⟨sty τ, e⟩) P) : Succ (x >>= fun r => needVal r >>= f) P :=
  Succ.bindValAt (Succ.mono hx fun _ h => h.1) hτ fun ⟨t, e⟩ hv => by
    dsimp only at hv; subst hv; exact hf e

/-- An operand of a slice type or a floating type has a value. -/
theorem Succ.bindAny {es : Array EnumInfo} {β : Type} {x : LM (Option AExpr)} {e : Ast.Expr} (hx : Succ x (ValOkT es vo e.ty))
    (hs : (Typed.isScalar es e vo || Typed.isFlt e) = true) {f : AExpr → LM β} {P : β → Prop}
    (hf : ∀ v, Succ (f v) P) : Succ (x >>= fun r => needVal r >>= f) P := by
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · obtain ⟨τ, hτ⟩ := scalarAt_of hs
    exact Succ.bindS hx hτ fun _ => hf _
  · obtain ⟨k, hk⟩ := isFlt_of hs
    exact Succ.bindF hx hk fun _ => hf _

/-! ### The floats slice's forms (`Typed.nodeF`) -/

theorem nodeF_floatConst (hc : Compat X Y) {ty : QualType} {v} (h : Typed.nodeF Y ty (.floatConst v) false vo am bf = true) :
    Succ (rvalueNode X ty (.floatConst v) true) (fun _ => True) := by
  rw [rvalueNode]
  cases v with
  | binary32 b =>
    simp only [Typed.nodeF, Typed.fltConstOk] at h
    exact Succ.bind (succ_styOfF hc.T (fltKind_beq.mp h)) fun t ht => by
      subst ht; dsimp only [fmtOf]; exact Succ.pure trivial
  | binary64 b =>
    simp only [Typed.nodeF, Typed.fltConstOk] at h
    exact Succ.bind (succ_styOfF hc.T (fltKind_beq.mp h)) fun t ht => by
      subst ht; dsimp only [fmtOf]; exact Succ.pure trivial
  | _ => simp [Typed.nodeF, Typed.fltConstOk] at h

theorem nodeF_convLvalue {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {e} (ih : IHL X Y e true vo am bf)
    (h : Typed.nodeF Y ty (.conv .lvalue e cf fe rp) false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .lvalue e cf fe rp) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hl, hf, hty⟩ := h
  obtain ⟨k, hk⟩ := isFlt_of hf
  have hk' : Slice.QualType.flt? ty = some k := (fltKind_beq.mp hty).trans hk
  (rw [rvalueNode]; all_goals (first | exact not_bfDesig (isBfDesig_of_lvalue hl) | skip))
  refine Succ.bind (ih hl) fun _ _ => Succ.bind (succ_styOfF hc.T hk') fun _ _ => ?_
  refine Succ.bind (succ_alignOfF hc.T hk) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (flt_nonvol hf)) fun _ _ => Succ.pure trivial

theorem nodeF_toBool {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IHT X Y e vo am bf)
    (h : Typed.nodeF Y ty (.conv .toBool e cf fe rp) false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .toBool e cf fe rp) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hf, -⟩ := h
  obtain ⟨k, hk⟩ := isFlt_of hf
  rw [rvalueNode]
  exact Succ.bindF (ih he) hk fun _ => Succ.bind (succ_condOfT _) fun _ _ =>
    Succ.map (succ_setFresh _) fun _ _ => trivial

theorem nodeF_logNot {ty : QualType} {e} (ih : IHT X Y e vo am bf)
    (h : Typed.nodeF Y ty (.logNot e) false vo am bf = true) : Succ (rvalueNode X ty (.logNot e) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hf, -⟩ := h
  obtain ⟨k, hk⟩ := isFlt_of hf
  rw [rvalueNode]
  exact Succ.bindF (ih he) hk fun _ => Succ.bind (succ_condOfT _) fun _ _ =>
    Succ.map (succ_setFresh _) fun _ _ => trivial

/-- A floating conversion (`Slice.fltConvOk`): the lowering's generic
conversion with the flag, which takes `fltConvFresh`. -/
theorem nodeF_conv (hc : Compat X Y) {cf fe : Bool} {rp} {ty : QualType} {k e} (ih : IHT X Y e vo am bf)
    (he : Typed.expr Y e true false vo am bf = true) (hk : Slice.fltConvOk Y.P.enums k e.ty ty = true)
    (hcode : rvalueNode X ty (.conv k e cf fe rp) true = (do
      let v ← needVal (← rvalue X e true)
      let t ← styOf X.P.enums X.T ty true
      match v.1, t with
      | .ptr, .ptr => pure (some v)
      | .flt _, _ | _, .flt _ =>
        match ty.ty with
        | .int .bool => fail "a floating conversion to _Bool that is not toBool"
        | _ => some <$> fltConvFresh t v
      | _, _ => some <$> convFresh t v)) :
    Succ (rvalueNode X ty (.conv k e cf fe rp) true) (fun _ => True) := by
  rw [hcode]
  simp only [Slice.fltConvOk, Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists] at hk
  -- `||` nests to the left.
  rcases hk with (⟨⟨hs, kt, hkt⟩, -⟩ | ⟨⟨⟨ke, hke⟩, hd⟩, -⟩) | ⟨⟨⟨ke, hke⟩, kt, hkt⟩, -⟩
  · -- An integer to a floating type.
    split at hs
    case h_2 => cases hs
    rename_i ke hke
    refine Succ.bindS (ih he) (sliceAt_of_slice hke) fun x => Succ.bind (succ_styOfF hc.T hkt) fun t ht => ?_
    subst ht
    dsimp only [sty_intK]
    rw [flt?_ty hkt]
    exact Succ.map (succ_fltConvFresh (.inl ⟨isIntSty_int _ _, _, rfl⟩)) fun _ _ => trivial
  · -- A floating value to an integer type other than `_Bool`.
    split at hd
    case h_2 => cases hd
    rename_i kt hkt
    refine Succ.bindF (ih he) hke fun x => Succ.bind (succ_styOf' hc.T (hc.enums ▸ hkt)) fun t ht => ?_
    subst ht
    dsimp only [sty_intK]
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hkt
    rcases ctype_slice ht with ⟨k', -, (hk' | ⟨_, hk', -⟩), hτ⟩ | ⟨q', τ', -, hτ⟩
    · cases hτ; subst hk'
      cases kt <;> first
        | exact absurd hd (by decide)
        | exact Succ.map (succ_fltConvFresh (.inr ⟨⟨_, rfl⟩, .inl (isIntSty_int _ _)⟩)) fun _ _ => trivial
    · cases hτ; subst hk'
      cases kt <;> first
        | exact absurd hd (by decide)
        | exact Succ.map (succ_fltConvFresh (.inr ⟨⟨_, rfl⟩, .inl (isIntSty_int _ _)⟩)) fun _ _ => trivial
    · cases hτ
  · -- Between the floating types.
    refine Succ.bindF (ih he) hke fun x => Succ.bind (succ_styOfF hc.T hkt) fun t ht => ?_
    subst ht
    rw [flt?_ty hkt]
    exact Succ.map (succ_fltConvFresh (.inr ⟨⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩)) fun _ _ => trivial

theorem nodeF_neg (hc : Compat X Y) {ty : QualType} {op k e} (ih : IHT X Y e vo am bf)
    (h : Typed.nodeF Y ty (.unary op k e) false vo am bf = true) : Succ (rvalueNode X ty (.unary op k e) true) (fun _ => True) := by
  cases op
  case bitNot => simp [Typed.nodeF] at h
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hf, hk, -⟩ := h
  obtain ⟨ke, hke⟩ := isFlt_of hf
  rw [Typed.fltOf, hke] at hk
  rw [rvalueNode]
  refine Succ.bindF (ih he) hke fun x => ?_
  exact Succ.bind (succ_checkFltKind hc.T hke hk) fun _ _ => Succ.map (succ_setFresh _) fun _ _ => trivial

/-- `va_arg(ap, double)` with the floats slice. -/
theorem nodeF_vaArg (hc : Compat X Y) {ty : QualType} {e} (ih : IHT X Y e vo am bf)
    (h : Typed.nodeF Y ty (.vaArg e) false vo am bf = true) : Succ (rvalueNode X ty (.vaArg e) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true] at h
  obtain ⟨⟨he, hp⟩, hk⟩ := h
  have hk : Slice.QualType.flt? ty = some .double := by
    revert hk; cases Slice.QualType.flt? ty with
    | none => intro h; cases h
    | some k => cases k <;> intro h <;> first | rfl | cases h
  obtain ⟨τp, hτp⟩ := ptrAt_of hp
  have hd : ty.ty = .float .double := flt?_ty hk
  rw [rvalueNode]
  refine Succ.bind (succ_styOfF hc.T hk) fun t ht => ?_
  subst ht
  rw [if_pos (by rw [hd]; rfl)]
  exact Succ.bindS (ih he) hτp fun v => Succ.bind (succ_asTy rfl) fun _ _ =>
    Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem fbinOf_some {op : ArithOp} (h : Slice.fltOp op = true) : ∃ o, fbinOf op = some o := by
  cases op <;> first | exact ⟨_, rfl⟩ | cases h

theorem nodeF_arith (hc : Compat X Y) {fe : Bool} {ty : QualType} {op k a b} (iha : IHT X Y a vo am bf) (ihb : IHT X Y b vo am bf)
    (h : Typed.nodeF Y ty (.arith op k a b fe) false vo am bf = true) :
    Succ (rvalueNode X ty (.arith op k a b fe) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hop, hk, ha, hb, hf, hba, -⟩ := h
  obtain ⟨ka, hka⟩ := isFlt_of hf
  rw [Typed.fltOf, hka] at hk
  obtain ⟨o, ho⟩ := fbinOf_some hop
  rw [rvalueNode]
  refine Succ.bindF (iha ha) hka fun ea => Succ.bindF (ihb hb) ((fltOf_eq hba).trans hka) fun eb => ?_
  refine Succ.bind (succ_checkFltKind hc.T hka hk) fun _ _ => Succ.bind (succ_asTy rfl) fun _ _ => ?_
  rw [ho]
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem nodeF_cmp (hc : Compat X Y) {fe : Bool} {ty : QualType} {op k a b} (iha : IHT X Y a vo am bf) (ihb : IHT X Y b vo am bf)
    (h : Typed.nodeF Y ty (.cmp op k a b fe) false vo am bf = true) :
    Succ (rvalueNode X ty (.cmp op k a b fe) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hk, ha, hb, hf, hba, -⟩ := h
  obtain ⟨ka, hka⟩ := isFlt_of hf
  rw [Typed.fltOf, hka] at hk
  have hck := (flt_sty (es := #[]) hka).2.2.2 k hk
  have hkp : k ≠ .pointer := by
    rintro rfl; cases ka <;> simp only [Typed.fltCmpOk] at hk <;> cases hk
  rw [rvalueNode]
  · refine Succ.bindF (iha ha) hka fun ea => Succ.bindF (ihb hb) ((fltOf_eq hba).trans hka) fun eb => ?_
    dsimp only
    rw [hc.T]; simp only [hck, ↓reduceIte]
    exact Succ.bind (succ_asTy rfl) fun _ _ => Succ.map (succ_setFresh _) fun _ _ => trivial
  · exact hkp

theorem nodeF_logAnd {ty : QualType} {a b} (iha : IHT X Y a vo am bf) (ihb : IHT X Y b vo am bf)
    (h : Typed.nodeF Y ty (.logAnd a b) false vo am bf = true) : Succ (rvalueNode X ty (.logAnd a b) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hsa, hsb, -⟩ := h
  rw [rvalueNode]
  refine Succ.bindAny (iha ha) hsa fun _ => Succ.bind (succ_condOfT _) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun x _ => ?_
  refine Succ.bind (succ_sub' (P := fun _ => True)
    (Succ.bindAny (ihb hb) hsb fun _ => succ_truthIntoT x _)) fun r hr => ?_
  exact Succ.bind (succ_emit _ (stOk_ite hr.2 stOk_instr)) fun _ _ => Succ.pure trivial

theorem nodeF_logOr {ty : QualType} {a b} (iha : IHT X Y a vo am bf) (ihb : IHT X Y b vo am bf)
    (h : Typed.nodeF Y ty (.logOr a b) false vo am bf = true) : Succ (rvalueNode X ty (.logOr a b) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hsa, hsb, -⟩ := h
  rw [rvalueNode]
  refine Succ.bindAny (iha ha) hsa fun _ => Succ.bind (succ_condOfT _) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun x _ => ?_
  refine Succ.bind (succ_sub' (P := fun _ => True)
    (Succ.bindAny (ihb hb) hsb fun _ => succ_truthIntoT x _)) fun r hr => ?_
  exact Succ.bind (succ_emit _ (stOk_ite stOk_instr hr.2)) fun _ _ => Succ.pure trivial

theorem nodeF_cond (hc : Compat X Y) {ty : QualType} {c a b} (ihc : IHT X Y c vo am bf) (iha : IHT X Y a vo am bf) (ihb : IHT X Y b vo am bf)
    (h : Typed.nodeF Y ty (.cond c a b) false vo am bf = true) : Succ (rvalueNode X ty (.cond c a b) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨hcc, hsc, ha, hb, hty⟩ := h
  rw [rvalueNode]
  refine Succ.bindAny (ihc hcc) (Bool.or_eq_true_iff.mpr hsc) fun _ =>
    Succ.bind (succ_condOfT _) fun ⟨_, _, _⟩ _ => ?_
  dsimp only
  split
  · refine Succ.bind (succ_sub' (iha ha)) fun ra hra => Succ.bind (succ_sub' (ihb hb)) fun rb hrb => ?_
    exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure trivial
  · rename_i hnv
    rcases hty with (⟨hv, -, -⟩ | ⟨⟨τ, hτ⟩, hta, htb⟩) | ⟨⟨k, hk⟩, hta, htb⟩
    · obtain ⟨t, qs, w⟩ := ty
      cases t <;> simp [Slice.isVoidTy] at hv
      exact absurd rfl hnv
    · rw [hτ] at hta htb
      refine Succ.bind (succ_styOfAt hc.T hc.enums hτ) fun t ht => ?_
      subst ht
      refine Succ.bind (succ_fresh _) fun _ _ => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindS (iha ha) hta fun _ =>
        Succ.bind (succ_asTy rfl) fun _ _ => succ_emitI _)) fun ra hra => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindS (ihb hb) htb fun _ =>
        Succ.bind (succ_asTy rfl) fun _ _ => succ_emitI _)) fun rb hrb => ?_
      exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure trivial
    · rw [hk] at hta htb
      refine Succ.bind (succ_styOfF hc.T hk) fun t ht => ?_
      subst ht
      refine Succ.bind (succ_fresh _) fun _ _ => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindF (iha ha) (fltKind_beq.mp hta) fun _ =>
        Succ.bind (succ_asTy rfl) fun _ _ => succ_emitI _)) fun ra hra => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindF (ihb hb) (fltKind_beq.mp htb) fun _ =>
        Succ.bind (succ_asTy rfl) fun _ _ => succ_emitI _)) fun rb hrb => ?_
      exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure trivial

theorem nodeF_comma {ty : QualType} {a b} (iha : IHT X Y a vo am bf) (ihb : IHT X Y b vo am bf)
    (h : Typed.nodeF Y ty (.comma a b) false vo am bf = true) : Succ (rvalueNode X ty (.comma a b) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  rw [rvalueNode]
  exact Succ.bind (iha h.1) fun _ _ => Succ.mono (ihb h.2.1) fun _ _ => trivial

theorem nodeF_assign (hc : Compat X Y) {ty : QualType} {l r} (ihl : IHL X Y l true vo am bf) (ihr : IHT X Y r vo am bf)
    (h : Typed.nodeF Y ty (.assign l r) false vo am bf = true) : Succ (rvalueNode X ty (.assign l r) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hl, hf, hr, hrl, -⟩ := h
  obtain ⟨k, hk⟩ := isFlt_of hf
  rw [rvalueNode_assign (fun _ h => by rw [flt?_ty hk] at h; cases h) (isBfDesig_of_lvalue hl)]
  refine Succ.bind (ihl hl) fun _ _ => Succ.bind (succ_styOfF hc.T hk) fun t ht => ?_
  subst ht
  refine Succ.bindF (ihr hr) ((fltOf_eq hrl).trans hk) fun _ => Succ.bind (succ_asTy rfl) fun _ _ => ?_
  exact Succ.bind (succ_alignOfF hc.T hk) fun _ _ => Succ.bind (succ_storeI _ _ _ _ (flt_nonvol hf)) fun _ _ => Succ.pure trivial

theorem nodeF_compoundAssign (hc : Compat X Y) {fe : Bool} {ty : QualType} {op k l r ct a b}
    (ihl : IHL X Y l true vo am bf) (ihr : IHT X Y r vo am bf)
    (h : Typed.nodeF Y ty (.compoundAssign op k l r ct a b fe) false vo am bf = true) :
    Succ (rvalueNode X ty (.compoundAssign op k l r ct a b fe) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, Bool.or_eq_true, and_assoc] at h
  obtain ⟨hop, hk, hl, hli, hr, hrc, -⟩ := h
  cases hkc : Slice.QualType.flt? ct with
  | none => rw [hkc] at hk; cases hk
  | some kc =>
  rw [hkc] at hk hrc
  obtain ⟨o, ho⟩ := fbinOf_some hop
  (rw [rvalueNode]; all_goals (first | exact not_bfDesig (isBfDesig_of_lvalue hl) | skip))
  refine Succ.bind (ihl hl) fun _ _ => Succ.bindF (ihr hr) (fltKind_beq.mp hrc) fun er => ?_
  -- The lvalue's type: an integer type other than `_Bool`, or floating.
  have hlv : l.ty.quals.volatile = false := by
    rcases hli with ⟨hi, -⟩ | hf
    · exact intTy_nonvol hi
    · exact flt_nonvol hf
  have key : ∃ tl, Succ (styOf X.P.enums X.T l.ty true) (· = tl) ∧ (C.alignOf Target.x86_64_linux X.P.enums l.ty.ty).isSome ∧
      (IsIntSty tl ∨ ∃ f, tl = .flt f) ∧ l.ty.ty ≠ .int .bool := by
    rcases hli with ⟨hi, hnb⟩ | hf
    · obtain ⟨kl, hkl⟩ := intTy_of hi
      refine ⟨_, succ_styOf' hc.T (hc.enums ▸ hkl), alignOf_slice (hc.enums ▸ hkl), .inl (isIntSty_sty kl), fun hb => ?_⟩
      simp only [Bool.not_eq_true', Typed.qIsBool, beq_eq_false_iff_ne] at hnb
      obtain ⟨t, qs, w, hq, -, ht⟩ := slice_ty hkl
      rw [hq] at hb; simp only [QualType.ty] at hb; subst hb
      rcases ctype_slice ht with ⟨k', -, (h1 | ⟨_, h1, -⟩), h2⟩ | ⟨_, _, h1, -⟩ <;> cases h1
      cases h2; exact hnb hkl
    · obtain ⟨kl, hkl⟩ := isFlt_of hf
      exact ⟨_, succ_styOfF hc.T hkl, (flt_sty hkl).2.1, .inr ⟨_, rfl⟩, by rw [flt?_ty hkl]; nofun⟩
  obtain ⟨tl, htl, hal, htl', hnb⟩ := key
  refine Succ.bind htl fun _ h1 => Succ.bind (succ_styOfF hc.T hkc) fun _ h2 => ?_
  subst h1 h2
  have hal' : Succ (alignOfQ X.T X.P.enums l.ty) (fun _ => True) := by
    rw [hc.T]; unfold alignOfQ
    obtain ⟨al, hal⟩ := Option.isSome_iff_exists.mp hal
    rw [hal]; exact Succ.pure trivial
  refine Succ.bind hal' fun _ _ => Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ hlv) fun _ _ => ?_
  dsimp only
  rw [if_neg (by simp [hlv])]
  split
  · exact absurd ‹_› hnb
  · refine Succ.bind (succ_fltConvFresh ?_) fun y hy => ?_
    · rcases htl' with h | ⟨f, rfl⟩
      · exact .inl ⟨h, _, rfl⟩
      · exact .inr ⟨⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩
    refine Succ.bind (succ_asTy hy) fun _ _ => Succ.bind (succ_asTy rfl) fun _ _ => ?_
    refine Succ.bind (succ_checkFltKind hc.T hkc hk) fun _ _ => ?_
    rw [ho]
    refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
    refine Succ.bind (succ_fltConvFresh ?_) fun _ _ => Succ.bind (succ_storeI _ _ _ _ hlv) fun _ _ => Succ.pure trivial
    rcases htl' with h | ⟨f, rfl⟩
    · exact .inr ⟨⟨_, rfl⟩, .inl h⟩
    · exact .inr ⟨⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩

theorem nodeF_incDec (hc : Compat X Y) {fe : Bool} {ty : QualType} {pre inc l k ct} (ihl : IHL X Y l true vo am bf)
    (h : Typed.nodeF Y ty (.incDec pre inc l k ct fe) false vo am bf = true) :
    Succ (rvalueNode X ty (.incDec pre inc l k ct fe) true) (fun _ => True) := by
  simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hl, hf, hct, hk, -⟩ := h
  obtain ⟨kl, hkl⟩ := isFlt_of hf
  rw [Typed.fltOf, hkl] at hk hct
  (rw [rvalueNode]; all_goals (first | exact not_bfDesig (isBfDesig_of_lvalue hl) | skip))
  refine Succ.bind (ihl hl) fun _ _ => Succ.bind (succ_styOfF hc.T hkl) fun _ h1 => ?_
  refine Succ.bind (succ_styOfF hc.T (fltKind_beq.mp hct)) fun _ h2 => ?_
  subst h1 h2
  refine Succ.bind (succ_alignOfF hc.T hkl) fun _ _ => Succ.bind (succ_fresh _) fun _ _ => ?_
  refine Succ.bind (succ_loadI _ _ _ _ (flt_nonvol hf)) fun _ _ => ?_
  dsimp only
  simp only [↓reduceIte]
  refine Succ.bind (succ_checkFltKind hc.T hkl hk) fun _ _ => Succ.bind (succ_asTy rfl) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  exact Succ.bind (succ_storeI _ _ _ _ (flt_nonvol hf)) fun _ _ => Succ.pure trivial

/-! ### Calls -/

/-- The signature of a function type whose parameters and result each
have a lowered type, or (the result) are `void`. -/
theorem sigOf?_of {es : Array EnumInfo} {f : FunType} {fl : Bool}
    (hp : ∀ q ∈ f.params, ∃ t, sigStyOf? es Target.x86_64_linux q.ty fl = some t)
    (hr : (∃ t, sigStyOf? es Target.x86_64_linux f.ret.ty fl = some t) ∨ Slice.isVoidTy f.ret = true) :
    ∃ sig, sigOf? es Target.x86_64_linux f fl = some sig := by
  have key : ∀ l : List QualType, (∀ q ∈ l, ∃ t, sigStyOf? es Target.x86_64_linux q.ty fl = some t) →
      ∃ ps, l.mapM (fun q => sigStyOf? es Target.x86_64_linux q.ty fl) = some ps := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons q qs ih =>
      obtain ⟨t, ht⟩ := hl q (by simp)
      obtain ⟨ps, hps2⟩ := ih fun q' hq' => hl q' (by simp [hq'])
      exact ⟨t :: ps, by simp [List.mapM_cons, ht, hps2]⟩
  obtain ⟨ps, hps2⟩ := key f.params hp
  unfold sigOf?
  rw [hps2]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨_, rfl⟩
  · rename_i c hnv
    rcases hr with ⟨t, ht⟩ | hv
    · exact ⟨_, by rw [ht]; rfl⟩
    · refine absurd ?_ hnv
      revert hv
      obtain ⟨t, qs, w⟩ := f.ret
      cases t <;> simp [Slice.isVoidTy, QualType.ty]

/-- A function type of the typing at the flags has a signature. -/
theorem sigOf?_okAt {es : Array EnumInfo} {f : FunType} {fl vo : Bool} (h : Typed.funTypeOk es f fl vo = true) :
    ∃ sig, sigOf? es Target.x86_64_linux f fl = some sig := by
  have hs : ∀ q : QualType, Typed.sigTyOk es q vo = true → ∃ t, sigStyOf? es Target.x86_64_linux q.ty fl = some t :=
    fun q hq => by
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (sigTyOk_sliceAt hq)
      exact ⟨_, sigStyOf?_of_styOf? (styOf?_sliceAtFl hτ)⟩
  have hf : ∀ q : QualType, (Slice.QualType.flt? q).isSome = true →
      ∃ t, sigStyOf? es Target.x86_64_linux q.ty true = some t := fun q hq => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hq
    exact ⟨_, sigStyOf?_of_styOf? (flt_sty (es := es) hk).1⟩
  cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  · obtain ⟨⟨-, hps⟩, hret⟩ := h
    exact sigOf?_of (fun q hq => hs q (hps q hq)) (hret.imp_left (hs _))
  · obtain ⟨⟨-, hps⟩, hret⟩ := h
    -- `||` nests to the left.
    exact sigOf?_of (fun q hq => (hps q hq).elim (hs q) (hf q)) (hret.imp_left (Or.elim · (hs _) (hf _)))

/-- A function type of the typing has no result returned in memory: its
result is a slice type, floating or `void`, not a structure or union. -/
theorem funTypeOk_notMem {es : Array EnumInfo} {f : FunType} {fl vo : Bool} {T : Target}
    {cs : Array Composite} {es' : Array EnumInfo} (h : Typed.funTypeOk es f fl vo = true) :
    C.retInMem T cs es' f.ret.ty = false := by
  cases hm : C.retInMem T cs es' f.ret.ty
  · rfl
  exfalso
  obtain ⟨k, hk⟩ := retInMem_comp' hm
  have hs : Typed.sigTyOk es f.ret vo = false := by
    cases hq : Typed.sigTyOk es f.ret vo
    · rfl
    · have := sigTyOk_sliceAt hq; rw [sliceAt_comp hk] at this; cases this
  have hf := flt?_comp hk
  have hv : Slice.isVoidTy f.ret = false := by
    revert hk; generalize f.ret = q; obtain ⟨t, qs, w⟩ := q
    intro hk; simp only [QualType.ty] at hk; subst hk; rfl
  cases fl <;> simp [Typed.funTypeOk, hs, hf, hv] at h

/-- A typed call's result is not returned in memory. -/
theorem typed_call_notMem {Y : Typed.Ctx} {fn args fty gen ty c l} {fl vo : Bool} {T : Target}
    {cs : Array Composite} {es' : Array EnumInfo}
    (h : Typed.expr Y (.mk (.call fn args fty gen) ty c l) fl false vo am bf = true) :
    C.retInMem T cs es' fty.ret.ty = false := by
  have hft : Typed.funTypeOk Y.P.enums (Frontend.Slice.callType fty args) fl vo = true := by
    cases fl <;> simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node',
      Bool.and_eq_true, and_assoc] at h <;> exact h.2.1
  simpa using funTypeOk_notMem (T := T) (cs := cs) (es' := es') hft

/-- Nor is that of a call a typed structure assignment's right operand. -/
theorem typed_assignCall_notMem {Y : Typed.Ctx} {lv fn args fty gen rty c' l' ty c l} {fl vo : Bool} {T : Target}
    {cs : Array Composite} {es' : Array EnumInfo}
    (h : Typed.expr Y (.mk (.assign lv (.mk (.call fn args fty gen) rty c' l')) ty c l) fl false vo am bf = true) :
    C.retInMem T cs es' fty.ret.ty = false := by
  cases fl
  · cases bf <;> simp only [Typed.expr, Typed.node', Typed.aggAssignOk, Bool.and_eq_true, Bool.or_false, and_assoc] at h <;>
    simpa using funTypeOk_notMem (T := T) (cs := cs) (es' := es') h.2.2.2.1
  · simp only [Typed.expr] at h
    split at h
    · simp only [Typed.nodeF, Bool.and_eq_true, and_assoc] at h
      exact typed_call_notMem h.2.2.1
    · cases bf <;> simp only [Typed.node', Typed.aggAssignOk, Bool.and_eq_true, Bool.or_false, and_assoc] at h <;>
      exact typed_call_notMem h.2.2.1

/-- A typed expression is no `MemStmt`. -/
theorem typed_memStmt? {X : ECtx} {Y : Typed.Ctx} {e : Ast.Expr} {fl vo am : Bool}
    (h : Typed.expr Y e fl false vo am bf = true) : memStmt? X e = none := by
  unfold memStmt?
  split
  · rw [typed_call_notMem h]; rfl
  · split
    · rw [typed_assignCall_notMem h]; rfl
    · rfl
  · rfl

/-- A `MemStmt` is no statement expression. -/
theorem memStmt?_view {X : ECtx} {e : Ast.Expr} {ms} (h : memStmt? X e = some ms) :
    Frontend.Stmt.voidStmtExpr? (.expr e) = none := by
  unfold memStmt? at h
  split at h <;> first | rfl | cases h

/-- A typed expression statement, at `mem := false`, is no `MemStmt`. -/
theorem typed_stmt_memStmt? {X : ECtx} {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vo am : Bool}
    (h : Typed.stmt Y ret (.expr e) fl false vo am bf = true) : memStmt? X e = none := by
  cases hm : memStmt? X e with
  | none => rfl
  | some ms =>
    rw [Typed.stmt] at h
    split at h
    · next hv => rw [memStmt?_view hm] at hv; cases hv
    · simp only [Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false] at h
      rw [typed_memStmt? h] at hm; cases hm

/-- `Lower.noEffect` is `Typed.noEffect`. -/
theorem noEffect_eq (e : Ast.Expr) : Lower.noEffect e = Typed.noEffect e := rfl

/-- A call `memCallOk` admits has its result returned in memory. -/
theorem memCallOk_retInMem {Y : Typed.Ctx} {fn args fty ty} {fl vo am : Bool}
    (h : Typed.memCallOk Y fn args fty ty fl vo am false = true) : C.retInMem Y.T Y.P.composites Y.P.enums fty.ret.ty = true := by
  simp only [Typed.memCallOk, Bool.and_eq_true] at h; exact h.1.1.1.1.2

/-- **A memory statement of the typing is a `MemStmt` of the lowering**,
in a lowering context of the typing's target and tables. -/
theorem memStmt?_of_typed {X : ECtx} {Y : Typed.Ctx} {e : Ast.Expr} {fl vo am : Bool} (hT : X.T = Y.T)
    (hc : X.P.composites = Y.P.composites) (he : X.P.enums = Y.P.enums) (h : Typed.memStmt Y e fl vo am false = true) :
    ∃ ms, memStmt? X e = some ms := by
  unfold Typed.memStmt at h
  split at h
  · exact ⟨_, by simp only [memStmt?, hT, hc, he, memCallOk_retInMem h, ↓reduceIte]; rfl⟩
  · split at h
    · rename_i l fn args fty _ rty _ _ _ _ _ _ c hl
      have hr : Typed.memCallOk Y fn args fty rty fl vo am false = true := by
        revert h; simp only [Bool.and_eq_true]; intro h; exact h.1.1.1.2
      exact ⟨.assign l c fn args fty, by simp only [memStmt?, hl, hT, hc, he, memCallOk_retInMem hr, ↓reduceIte]⟩
    · cases h
  · cases h

/-- A typed expression statement that is no `MemStmt` is a typed
expression. -/
theorem typed_stmt_expr {X : ECtx} {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vo mem : Bool}
    (hT : X.T = Y.T) (hc : X.P.composites = Y.P.composites) (he : X.P.enums = Y.P.enums)
    (hv : Frontend.Stmt.voidStmtExpr? (.expr e) = none) (hm : memStmt? X e = none)
    (h : Typed.stmt Y ret (.expr e) fl false vo false false mem = true) : Typed.expr Y e fl false vo = true := by
  rw [Typed.stmt] at h
  split at h
  · next hv' => rw [hv] at hv'; cases hv'
  · simp only [Bool.or_eq_true, Bool.not_false, Bool.true_and] at h
    rcases h with h | h
    · exact h
    · obtain ⟨ms, hms⟩ := memStmt?_of_typed hT hc he (Bool.and_eq_true_iff.mp h).2
      rw [hm] at hms; cases hms

theorem succ_sigOf {es : Array EnumInfo} {T : Target} (hT : T = Target.x86_64_linux) {f : FunType} (h : Typed.funTypeOk es f fl vo = true) :
    Succ (sigOf es T f fl) (fun sig => f.params.mapM (fun q => styOf? es Target.x86_64_linux q.ty fl) = some sig.params) := by
  subst hT
  obtain ⟨sig, hs⟩ := sigOf?_okAt h
  unfold sigOf; rw [hs]; exact Succ.pure (sigOf?_params hs)

/-- The arguments have the lowered types of the parameters `qs`. -/
def ArgsOk (es : Array EnumInfo) (fl : Bool) (qs : List QualType) (vs : List AExpr) : Prop :=
  qs.mapM (fun q => styOf? es Target.x86_64_linux q.ty fl) = some (vs.map (·.1))

/-- The induction hypothesis for a call's arguments. -/
abbrev IHA (X : ECtx) (Y : Typed.Ctx) (args : Array Ast.Expr) (fl vo : Bool) (am : Bool := false) (bf : Bool := false) : Prop :=
  ∀ qs, Typed.argList Y args.toList qs fl false vo am bf = true → Succ (rvalueArgs X args fl) (ArgsOk Y.P.enums fl qs)

theorem node_call (hc : Compat X Y) {ty : QualType} {fn args fty gen} (ihf : IH X Y fn fl vo am bf) (iha : IHA X Y args fl vo am bf)
    (h : Typed.node' Y ty (.call fn args fty gen) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.call fn args fty gen) fl) (fun _ => True) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨hcal, hft, -, -, hargs, -⟩ := h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hcal
  by_cases hd : ∃ f t c l cf fe rp t' c' l',
      fn = .mk (.conv .functionDecay (.mk (.var (.global f)) t c l) cf fe rp) t' c' l'
  case' pos =>
    obtain ⟨f, t, c, l, cf, fe, rp, t', c', l', rfl⟩ := hd
    rw [rvalueNode]
    dsimp only
    refine Succ.bind (succ_symRef hc ?_) fun _ _ => ?_
    · rcases hcal with hcal | ⟨he, -⟩
      · simpa [Typed.callee] using hcal
      · exact expr_direct_link he
    refine Succ.bind (Succ.pure (P := fun _ => True) trivial) fun _ _ => ?_
  case' neg =>
    obtain ⟨he, hp⟩ : Typed.expr Y fn fl false vo am bf = true ∧ Typed.isFnPtrE Y.P.enums fn vo = true := by
      rcases hcal with hcal | h
      · obtain ⟨f, t, c, l, cf, fe, rp, t', c', l', heq, -⟩ := callee_inv hcal
        exact absurd ⟨f, t, c, l, cf, fe, rp, t', c', l', heq⟩ hd
      · exact h
    rw [rvalueNode]
    all_goals try exact fun f t c l cf fe rp t' c' l' h => hd ⟨f, t, c, l, cf, fe, rp, t', c', l', h⟩
    dsimp only
    refine Succ.bind (ihf he) fun r hr => ?_
    obtain ⟨τ, hτ⟩ := fnPtrAt_of hp
    obtain ⟨v, rfl, hv⟩ := hr _ hτ
    have hvp : v.1 = .ptr := hv
    refine Succ.bind (succ_needVal rfl) fun _ h => Succ.bind (succ_asTy (h ▸ hvp)) fun _ _ => ?_
    refine Succ.bind (Succ.pure (P := fun _ => True) trivial) fun _ _ => ?_
  all_goals
    refine Succ.bind (iha _ hargs) fun vs hvs => ?_
    refine Succ.bind (succ_sigOf hc.T (hc.enums ▸ hft)) fun sig hps => ?_
    have hp : vs.map (·.1) = sig.params := by
      unfold ArgsOk at hvs; rw [hc.enums] at hps; exact Option.some.inj (hvs.symm.trans hps)
    cases hr : sig.ret with
    | none => exact Succ.bind (succ_emitI _ (by simp [Instr.sigOk, hp])) fun _ _ => Succ.pure trivial
    | some t =>
      exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _ (by simp [Instr.sigOk, hp, hr]))
        fun _ _ => Succ.pure trivial

theorem list_cons (hc : Compat X Y) {e es q qs}
    (ih : Typed.expr Y e fl false vo am bf = true → Succ (rvalue X e fl) (fun _ => True))
    (ihs : Typed.argList Y es qs fl false vo am bf = true → Succ (rvalueList X es fl) (ArgsOk Y.P.enums fl qs))
    (h : Typed.argList Y (e :: es) (q :: qs) fl false vo am bf = true) : Succ (rvalueList X (e :: es) fl) (ArgsOk Y.P.enums fl (q :: qs)) := by
  cases fl
  · simp only [Typed.argList, Bool.and_eq_true, and_assoc, beq_iff_eq] at h
    obtain ⟨he, hq, hs, hl⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    rw [rvalueList]
    exact Succ.bindValAt (ih_of hc ih he) (by rw [← tyOf_eq]; exact hq.trans hτ) fun v hv =>
      Succ.bind (ihs hl) fun vs hvs => Succ.pure (by
        unfold ArgsOk at hvs ⊢
        simp [List.mapM_cons, styOf?_sliceAtFl hτ, hvs, hv])
  · simp only [Typed.argList, Typed.sameVal, Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h
    obtain ⟨he, hqs, hqf, hq, hl⟩ := h
    rw [rvalueList]
    rcases hq with hs | hf
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      exact Succ.bindS (ihT_of hc ih he) (hqs.trans hτ) fun _ => Succ.bind (ihs hl) fun vs hvs => Succ.pure (by
        unfold ArgsOk at hvs ⊢
        simp [List.mapM_cons, styOf?_sliceAtFl hτ, hvs])
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
      exact Succ.bindF (ihT_of hc ih he) ((fltKind_beq.mp hqf).trans hk) fun _ => Succ.bind (ihs hl)
        fun vs hvs => Succ.pure (by
          unfold ArgsOk at hvs ⊢
          simp [List.mapM_cons, (flt_sty hk).1, hvs])

/-! ### The induction over expressions -/

theorem Succ.triv {α : Type} {x : LM α} {P : α → Prop} (h : Succ x P) : Succ x (fun _ => True) :=
  Succ.mono h fun _ _ => trivial

/-- The typing facts of a node with the flag: those of `Typed.node'`
at the flag, or (with the flag) of `Typed.nodeF`. -/
theorem expr_node {vo am bf : Bool} {n : ExprNode} {ty : QualType} {c l} (h : Typed.expr Y (.mk n ty c l) fl false vo am bf = true) :
    Typed.node' Y ty n fl false vo am bf = true ∨ (fl = true ∧ Typed.nodeF Y ty n false vo am bf = true) := by
  cases fl
  · exact .inl (by simpa [Typed.expr] using h)
  · simp only [Typed.expr] at h
    split at h
    · exact .inr ⟨rfl, h⟩
    · exact .inl h

/-- A scalar assignment's operands' typing facts, at either flag (a
structure assignment is excluded by the lvalue's type). -/
theorem expr_assignScalar {am bf : Bool} {vo : Bool} {lv rv : Ast.Expr} {ty : QualType} {c l}
    (h : Typed.expr Y (.mk (.assign lv rv) ty c l) fl false vo am bf = true) (hk : ∀ k, lv.ty.ty ≠ .composite k)
    (hnb : bf = true → isBfDesig lv = false) :
    Typed.lvalue Y lv fl false vo am bf = true ∧ Typed.expr Y rv fl false vo am bf = true := by
  rcases expr_node h with h' | ⟨rfl, h'⟩
  · obtain ⟨g₁, -, g₂, -⟩ := node'_assignScalarAt h' hk hnb
    exact ⟨g₁, g₂⟩
  · simp only [Typed.nodeF, Bool.and_eq_true] at h'
    exact ⟨h'.1.1.1.1, h'.1.1.2⟩

/-- A structure assignment's typing facts, at either flag (the floats
slice's assignment is of a floating lvalue). -/
theorem expr_assignAgg {am bf : Bool} {vo : Bool} {lv e : Ast.Expr} {cf fe : Bool} {rp} {rty : QualType} {c' l'} {ty : QualType}
    {c l} {k : Nat}
    (h : Typed.expr Y (.mk (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty c l) fl false vo am bf = true)
    (hk : lv.ty.ty = .composite k) :
    Typed.lvalue Y lv fl false vo am bf = true ∧ Typed.lvalue Y e fl false vo am bf = true ∧
      Typed.aggAssignOk Y lv (.mk (.conv .lvalue e cf fe rp) rty c' l') ty fl false vo am bf = true := by
  rcases expr_node h with h' | ⟨rfl, h'⟩
  · exact node'_assignAgg h' hk
  · exfalso
    obtain ⟨ln, ⟨t, q, w⟩, lc, ll⟩ := lv
    simp only [Ast.Expr.ty, QualType.ty] at hk
    subst hk
    simp only [Typed.nodeF, Bool.and_eq_true] at h'
    exact Bool.false_ne_true h'.1.1.1.2

/-! ### The atomic operations' value forms (at `atom := true`) -/

theorem node_atomicLoad (hc : Compat X Y) {ty : QualType} {obj o b} (ihl : IHL X Y obj fl vo am bf)
    (h : Typed.node' Y ty (.atomicLoad obj o b) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.atomicLoad obj o b) fl) (fun _ => True) := by
  cases am <;> cases b <;> simp only [Typed.node', Bool.and_eq_true, reduceCtorEq] at h
  obtain ⟨⟨⟨hl, hs⟩, ho⟩, -⟩ := h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨al, lk, hA⟩ := atomAcc_some hc.typedT hτ fl
  rw [← hc.T, ← hc.enums] at hA
  rw [rvalueNode, hA]
  simp only [ho, ↓reduceIte]
  exact Succ.bind (ihl hl) fun _ _ => Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ =>
    Succ.pure trivial

theorem node_atomicStore (hc : Compat X Y) {ty : QualType} {obj val o b} (ihl : IHL X Y obj fl vo am bf)
    (ihr : IH X Y val fl vo am bf) (h : Typed.node' Y ty (.atomicStore obj val o b) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.atomicStore obj val o b) fl) (fun _ => True) := by
  cases am <;> cases b <;> simp only [Typed.node', Bool.and_eq_true, reduceCtorEq] at h
  obtain ⟨⟨⟨⟨⟨hl, hs⟩, ho⟩, hr⟩, hv⟩, -⟩ := h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨al, lk, hA⟩ := atomAcc_some hc.typedT hτ fl
  rw [← hc.T, ← hc.enums] at hA
  have hv' : Slice.QualType.sliceAt? Y.P.enums vo val.ty = some τ := by
    rw [← tyOf_eq, ← hτ]; exact beq_iff_eq.mp hv
  rw [rvalueNode, hA]
  simp only [ho, ↓reduceIte]
  exact Succ.bind (ihl hl) fun _ _ => Succ.bindValAt (ihr hr) hv' fun _ hv => Succ.bind (succ_asTy hv) fun _ _ =>
    Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem node_atomicExchange (hc : Compat X Y) {ty : QualType} {obj val o b} (ihl : IHL X Y obj fl vo am bf)
    (ihr : IH X Y val fl vo am bf) (h : Typed.node' Y ty (.atomicExchange obj val o b) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.atomicExchange obj val o b) fl) (fun _ => True) := by
  cases am <;> cases b <;> simp only [Typed.node', Bool.and_eq_true, reduceCtorEq] at h
  obtain ⟨⟨⟨⟨hl, hs⟩, hr⟩, hv⟩, -⟩ := h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨al, lk, hA⟩ := atomAcc_some hc.typedT hτ fl
  rw [← hc.T, ← hc.enums] at hA
  have hv' : Slice.QualType.sliceAt? Y.P.enums vo val.ty = some τ := by
    rw [← tyOf_eq, ← hτ]; exact beq_iff_eq.mp hv
  rw [rvalueNode, hA]
  exact Succ.bind (ihl hl) fun _ _ => Succ.bindValAt (ihr hr) hv' fun _ hv => Succ.bind (succ_asTy hv) fun _ _ =>
    Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem node_atomicRMW (hc : Compat X Y) {ty : QualType} {op obj val old o} (ihl : IHL X Y obj fl vo am bf)
    (ihr : IH X Y val fl vo am bf) (h : Typed.node' Y ty (.atomicRMW op obj val old o) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.atomicRMW op obj val old o) fl) (fun _ => True) := by
  rcases op with ⟨op, k, ct, c₁, c₂, _ | _⟩ | _ | _ | _ <;> cases am <;>
    simp only [Typed.node', Bool.and_eq_true, reduceCtorEq] at h
  simp only [and_assoc, Bool.not_eq_true'] at h
  obtain ⟨hop, hl, hs, hi, hb, hk, hci, hcb, hce, hr, hrc, -, hw, -⟩ := h
  have hce' : ∀ e, ct.ty ≠ .enum e := fun e he => by simp [he] at hce
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨k0, rfl, hna, hk0b, hk0⟩ := atomTyOf_int hτ hi hb
  obtain ⟨kc, hcsl, hct, -, hkcok⟩ := qIsIntTy_int hci hcb hce'
  have hwid := atomWidthOk_bits hc.typedT hw hna hct hk0 hkcok
  obtain ⟨al, lk, hA⟩ := atomAcc_some hc.typedT hτ fl
  rw [← hc.T, ← hc.enums] at hA
  obtain ⟨rop, hrop⟩ : ∃ r, armwOf op = some r := by
    cases op <;> simp [Typed.atomArithOp] at hop <;> exact ⟨_, rfl⟩
  have hsc : styOf? X.P.enums X.T ct.ty fl = some (sty (.int kc)) := by
    rw [hc.T, hc.enums]; exact styOf?_sliceFl hcsl
  have hbq : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false := by
    unfold isBoolQ; rw [hna]; cases k0 <;> first | exact absurd rfl hk0b | rfl
  have hrv : Slice.QualType.sliceAt? Y.P.enums vo val.ty = some (.int kc) := by
    cases op <;> simp only [Typed.atomArithOp, Bool.false_eq_true] at hop <;>
    · simp only [Typed.rightOkC, beq_iff_eq] at hrc
      rw [← tyOf_eq, hrc]; exact sliceAt_of_slice hcsl
  have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hcsl]; exact hk
  simp only [sty_intK] at hA hsc
  rw [rvalueNode, hA, hrop, hsc]
  simp only [hbq, Bool.false_eq_true, ↓reduceIte, show ¬ (kbits kc).n < (kbits k0).n by omega]
  refine Succ.bind (succ_checkKindAt (sliceAt_of_slice (vo := vo) hcsl) hk') fun _ _ => ?_
  refine Succ.bind (ihl hl) fun _ _ => ?_
  refine Succ.bindValAt (ihr hr) hrv fun vr hvr => ?_
  refine Succ.bind (succ_asInt (hvr.trans (sty_intK kc))) fun ⟨_, _, _⟩ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ =>
    Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  cases old
  · refine Succ.bind (succ_convFresh ⟨_, _, rfl⟩ ⟨_, _, rfl⟩) fun u hu => ?_
    refine Succ.bind (succ_arithExpr op hu ⟨_, _, rfl⟩ ⟨_, _, hvr.trans (sty_intK kc)⟩
      (fun _ => hvr.trans (sty_intK kc))) fun e he => ?_
    refine Succ.bind (succ_setFresh e) fun z hz => ?_
    exact Succ.map (succ_convFresh (hz.trans he ▸ ⟨_, _, rfl⟩) ⟨_, _, rfl⟩) fun _ _ => trivial
  · exact Succ.pure trivial

theorem node_atomicFence {ty : QualType} {o} :
    Succ (rvalueNode X ty (.atomicFence o) fl) (fun _ => True) := by
  rw [rvalueNode]
  exact Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem node_atomicSignalFence {ty : QualType} {o} :
    Succ (rvalueNode X ty (.atomicSignalFence o) fl) (fun _ => True) := by
  rw [rvalueNode]
  exact Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

mutual
/-- **Expressions**: lowering a `Typed` expression succeeds, at either
flag. -/
theorem rvalue_ok {bf : Bool} (hc : Compat X Y) : ∀ (e : Ast.Expr) (fl : Bool), Typed.expr Y e fl false vo am bf = true →
    Succ (rvalue X e fl) (fun _ => True)
  | .mk n ty _ _, fl, h => by
    rw [rvalue]
    exact node_ok hc ty n fl (expr_node h)
termination_by e _ _ => sizeOf e

theorem node_ok {bf : Bool} (hc : Compat X Y) : ∀ (ty : QualType) (n : ExprNode) (fl : Bool),
    Typed.node' Y ty n fl false vo am bf = true ∨ (fl = true ∧ Typed.nodeF Y ty n false vo am bf = true) →
    Succ (rvalueNode X ty n fl) (fun _ => True)
  | _, .intConst _, fl, h => h.elim (fun h => Succ.triv (node_intConst hc h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .sizeofType .., fl, h => h.elim (fun h => Succ.triv (node_sizeofType hc h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .alignofType .., fl, h => h.elim (fun h => Succ.triv (node_alignofType hc h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .conv .arrayDecay e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convArray (lvalue_succ hc e fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .conv .toVoid e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convVoid (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .conv .nullToPointer e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convNull (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .conv .pointerToPointer e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convPtr (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .conv .intPromotion e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convInt hc (ih_of hc (rvalue_ok hc e fl)) rfl h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .ptrAdd p i _ _, fl, h => h.elim (fun h => Succ.triv (node_ptrAdd (ih_of hc (rvalue_ok hc p fl)) (ih_of hc (rvalue_ok hc i fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .ptrDiff a b _, fl, h => h.elim (fun h => Succ.triv (node_ptrDiff hc (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .addrOf e, fl, h => h.elim (fun h => Succ.triv (node_addrOf (lvalue_succ hc e fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .ptrCompoundAssign l i _ _, fl, h => h.elim (fun h => Succ.triv (node_ptrCompoundAssign hc (lvalue_succ hc l fl) (ih_of hc (rvalue_ok hc i fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .ptrIncDec _ _ l _, fl, h => h.elim (fun h => Succ.triv (node_ptrIncDec hc (lvalue_succ hc l fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .call fn args _ _, fl, h => h.elim (fun h => Succ.triv (node_call hc (ih_of hc (rvalue_ok hc fn fl)) (args_succ hc args fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .builtin _ ⟨[e]⟩ _ _, fl, h => h.elim (fun h => Succ.triv (node_builtin (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .builtin b ⟨[]⟩ _ _, fl, h => h.elim (fun h => Succ.triv (node_unreachable h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .builtin _ ⟨[a, b, p]⟩ _ _, fl, h => h.elim (fun h => Succ.triv (node_three hc (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) (ih_of hc (rvalue_ok hc p fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .conv .usualArith e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convInt hc (ih_of hc (rvalue_ok hc e fl)) rfl h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp only [Typed.nodeF, Bool.and_eq_true] at hF
      exact nodeF_conv hc (ihT_of hc (rvalue_ok hc e true)) hF.1 hF.2 (by rw [rvalueNode] <;> first | rfl | nofun)
  | _, .conv .defaultArgPromotion e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convInt hc (ih_of hc (rvalue_ok hc e fl)) rfl h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp only [Typed.nodeF, Bool.and_eq_true] at hF
      exact nodeF_conv hc (ihT_of hc (rvalue_ok hc e true)) hF.1 hF.2 (by rw [rvalueNode] <;> first | rfl | nofun)
  | _, .conv .assign e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convInt hc (ih_of hc (rvalue_ok hc e fl)) rfl h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp only [Typed.nodeF, Bool.and_eq_true] at hF
      exact nodeF_conv hc (ihT_of hc (rvalue_ok hc e true)) hF.1 hF.2 (by rw [rvalueNode] <;> first | rfl | nofun)
  | _, .conv .cast e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convInt hc (ih_of hc (rvalue_ok hc e fl)) rfl h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp only [Typed.nodeF, Bool.and_eq_true] at hF
      exact nodeF_conv hc (ihT_of hc (rvalue_ok hc e true)) hF.1 hF.2 (by rw [rvalueNode] <;> first | rfl | nofun)
  | _, .conv .lvalue e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convLvalue hc (lvalue_succ hc e fl) (bfBase_succ hc e fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_convLvalue hc (lvalue_succ hc e true) hF
  | _, .conv .toBool e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_toBool (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_toBool (ihT_of hc (rvalue_ok hc e true)) hF
  | _, .unary _ _ e, fl, h => h.elim (fun h => Succ.triv (node_unary (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_neg hc (ihT_of hc (rvalue_ok hc e true)) hF
  | _, .logNot e, fl, h => h.elim (fun h => Succ.triv (node_logNot (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_logNot (ihT_of hc (rvalue_ok hc e true)) hF
  | _, .arith _ _ a b _, fl, h => h.elim (fun h => Succ.triv (node_arith (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_arith hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ .pointer a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpPtr (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ (.signed _) a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ (.unsigned _) a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ .float a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ .double a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ .longDouble a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ .complexFloat a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cmp _ .complexDouble a b _, fl, h => h.elim (fun h => Succ.triv (node_cmpInt nofun (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cmp hc (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .logAnd a b, fl, h => h.elim (fun h => Succ.triv (node_logAnd (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_logAnd (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .logOr a b, fl, h => h.elim (fun h => Succ.triv (node_logOr (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_logOr (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .cond c a b, fl, h => h.elim (fun h => Succ.triv (node_cond hc (ih_of hc (rvalue_ok hc c fl)) (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_cond hc (ihT_of hc (rvalue_ok hc c true)) (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .comma a b, fl, h => h.elim (fun h => Succ.triv (node_comma (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_comma (ihT_of hc (rvalue_ok hc a true)) (ihT_of hc (rvalue_ok hc b true)) hF
  | _, .assign l r, fl, h => h.elim (fun h => Succ.triv (node_assign hc (lvalue_succ hc l fl) (ih_of hc (rvalue_ok hc r fl))
      (fun e _ _ _ _ _ _ _ => lvalue_succ hc e fl) (bfBase_succ hc l fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_assign hc (lvalue_succ hc l true) (ihT_of hc (rvalue_ok hc r true)) hF
  | _, .compoundAssign _ _ l r _ _ _ _, fl, h => h.elim (fun h => Succ.triv (node_compoundAssign hc (lvalue_succ hc l fl) (ih_of hc (rvalue_ok hc r fl)) (bfBase_succ hc l fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_compoundAssign hc (lvalue_succ hc l true) (ihT_of hc (rvalue_ok hc r true)) hF
  | _, .incDec _ _ l _ _ _, fl, h => h.elim (fun h => Succ.triv (node_incDec hc (lvalue_succ hc l fl) (bfBase_succ hc l fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_incDec hc (lvalue_succ hc l true) hF
  | _, .floatConst _, fl, h => h.elim (fun h => by simp [Typed.node'] at h) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_floatConst hc hF
  | _, (.var _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.stringLit _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.deref _ _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.member _ _ _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.bitField _ _ _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, .vaArg e, fl, h => h.elim (fun h => Succ.triv (node_vaArg hc (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF; exact nodeF_vaArg hc (ihT_of hc (rvalue_ok hc e true)) hF
  | _, (.compoundLit _ _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.stmtExpr _ _ _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, .conv .functionDecay e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convFun (lvalue_succ hc e fl) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .conv .pointerToInt e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convPtrInt hc (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, .conv .intToPointer e _ _ _, fl, h => h.elim (fun h => Succ.triv (node_convIntPtr (ih_of hc (rvalue_ok hc e fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF, Slice.fltConvOk] at hF
  | _, (.conv .toTransparentUnion _ _ _ _), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF, Typed.intConv, Slice.fltConvOk] at h
  | _, (.complexConst ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.vlaSizeof ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.vmPtrAdd ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.vmPtrDiff ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.complexPart ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, (.intPtrAddAssign ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  -- The atomic value nodes, at `atom := true` (docs/design/ATOMICS.md, A5-4).
  | _, .atomicLoad obj _ _, fl, h => h.elim (fun h => node_atomicLoad hc (lvalue_succ hc obj fl) h) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .atomicStore obj val _ _, fl, h => h.elim (fun h => node_atomicStore hc (lvalue_succ hc obj fl)
      (ih_of hc (rvalue_ok hc val fl)) h) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .atomicExchange obj val _ _, fl, h => h.elim (fun h => node_atomicExchange hc (lvalue_succ hc obj fl)
      (ih_of hc (rvalue_ok hc val fl)) h) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .atomicRMW _ obj val _ _, fl, h => h.elim (fun h => node_atomicRMW hc (lvalue_succ hc obj fl)
      (ih_of hc (rvalue_ok hc val fl)) h) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, (.atomicCompareExchange ..), fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
  | _, .atomicFence _, fl, _ => node_atomicFence
  | _, .atomicSignalFence _, _, _ => node_atomicSignalFence
  | _, .builtin _ ⟨[a, b]⟩ _ _, fl, h => h.elim (fun h => Succ.triv (node_two (ih_of hc (rvalue_ok hc a fl)) (ih_of hc (rvalue_ok hc b fl)) h)) fun hF => by
      obtain ⟨rfl, hF⟩ := hF
      simp +decide [Typed.nodeF] at hF
  | _, .builtin _ ⟨_ :: _ :: _ :: _ :: _⟩ _ _, fl, h => by
      rcases h with h | ⟨-, h⟩ <;> simp +decide [Typed.node', Typed.nodeF] at h
termination_by _ n _ _ => sizeOf n

/-- **Bit-field designators**: lowering the address of a typed
bit-field designator's structure designator (at `bf := true`) succeeds. -/

theorem bfBase_succ (hc : Compat X Y) : ∀ (e : Ast.Expr) (fl : Bool) (x : Ast.Expr) (c : CompositeId) (i : Nat) (bty : QualType)
    (c₀ : ValueCat) (l₀ : SrcPos), e = .mk (.bitField x c i) bty c₀ l₀ → IHL X Y x fl vo am true
  | .mk (.bitField x _ _) _ _ _, fl, _, _, _, _, _, _, he => by
      obtain ⟨hx, -, -⟩ := Ast.ExprNode.bitField.inj (Ast.Expr.mk.inj he).1
      exact hx ▸ lvalue_succ hc x fl
  | .mk (.var (.local _)) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.var (.global _)) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.deref e _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.member e _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.intConst _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.floatConst _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.stringLit _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.conv _ _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.unary _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.logNot _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.arith _ _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.cmp _ _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.ptrAdd _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.ptrDiff _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.logAnd _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.logOr _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.cond _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.comma _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.addrOf _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.assign _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.compoundAssign _ _ _ _ _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.ptrCompoundAssign _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.incDec _ _ _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.ptrIncDec _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.call _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.builtin _ _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.vaArg _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.compoundLit _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.stmtExpr _ _ _) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.complexConst ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.vlaSizeof ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.vmPtrAdd ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.vmPtrDiff ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.complexPart ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.intPtrAddAssign ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicLoad ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicStore ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicExchange ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicRMW ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicCompareExchange ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicFence ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.atomicSignalFence ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.sizeofType ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
  | .mk (.alignofType ..) _ _ _, _, _, _, _, _, _, _, he => by cases he
termination_by e _ _ _ _ _ _ _ _ => sizeOf e

/-- **Designators**: lowering the address of a `Typed` designator
succeeds, at either flag. -/

theorem lvalue_succ {bf : Bool} (hc : Compat X Y) : ∀ (e : Ast.Expr) (fl : Bool), IHL X Y e fl vo am bf
  | .mk (.var (.local _)) _ _ _, _, h => lvalue_var_local hc h
  | .mk (.var (.global _)) _ _ _, _, h => lvalue_var_global hc h
  | .mk (.deref e _) _ _ _, fl, h => lvalue_deref (ih_of hc (rvalue_ok hc e fl)) h
  | .mk (.member e _ _) _ _ _, fl, h => lvalue_member hc (lvalue_succ hc e fl) h
  | .mk (.intConst _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.floatConst _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.stringLit _) _ _ _, _, h => lvalue_str hc h
  | .mk (.conv _ _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.unary _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.logNot _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.arith _ _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.cmp _ _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrAdd _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrDiff _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.logAnd _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.logOr _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.cond _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.comma _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.addrOf _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.bitField _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.assign _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.compoundAssign _ _ _ _ _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrCompoundAssign _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.incDec _ _ _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrIncDec _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.call _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.builtin _ _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.vaArg _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.compoundLit _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.stmtExpr _ _ _) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.complexConst ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.vlaSizeof ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.vmPtrAdd ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.vmPtrDiff ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.complexPart ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.intPtrAddAssign ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicLoad ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicStore ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicExchange ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicRMW ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicCompareExchange ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicFence ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicSignalFence ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.sizeofType ..) _ _ _, _, h => by simp [Typed.lvalue] at h
  | .mk (.alignofType ..) _ _ _, _, h => by simp [Typed.lvalue] at h
termination_by e _ _ => sizeOf e

theorem args_succ {bf : Bool} (hc : Compat X Y) : ∀ (args : Array Ast.Expr) (fl : Bool), IHA X Y args fl vo am bf
  | ⟨es⟩, fl, qs, h => by
    rw [rvalueArgs]
    exact list_succ hc es fl qs h
termination_by args _ _ _ => sizeOf args

/-- **Arguments**: lowering `Typed` arguments succeeds, at either flag. -/

theorem list_succ {bf : Bool} (hc : Compat X Y) : ∀ (es : List Ast.Expr) (fl : Bool) (qs : List QualType),
    Typed.argList Y es qs fl false vo am bf = true → Succ (rvalueList X es fl) (ArgsOk Y.P.enums fl qs)
  | [], _, [], _ => by rw [rvalueList]; exact Succ.pure rfl
  | [], _, _ :: _, h => by simp [Typed.argList] at h
  | e :: es, fl, q :: qs, h => list_cons hc (rvalue_ok hc e fl) (list_succ hc es fl qs) h
  | _ :: _, _, [], h => by simp [Typed.argList] at h
termination_by es _ _ _ => sizeOf es
end

/-- **Expressions**: lowering a `Typed` expression succeeds, with a
value of the lowered type of its slice type when its type is in the
slice (`ValOk`). -/
theorem rvalue_succ (hc : Compat X Y) (e : Ast.Expr) : IH X Y e fl vo am bf :=
  ih_of hc (rvalue_ok hc e fl)

/-- **Expressions, with the flag**: also, when its type is floating, a
value of its floating type (`FltOk`). -/
theorem rvalue_succT (hc : Compat X Y) (e : Ast.Expr) : IHT X Y e vo am bf :=
  ihT_of hc (rvalue_ok hc e true)

end VerifiedCC.Proof.Lower
