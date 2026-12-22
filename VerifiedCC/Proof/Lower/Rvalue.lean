/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Lower.SliceV
import VerifiedCC.Proof.Lower.CodeRun
import VerifiedCC.Frontend.IdentityCastFacts

/-!
# The lowering of `Typed` expressions succeeds

One lemma per form of `Typed.node'`, from the success of its operands
(`node_*`), at either value of the lowering's flag: in a lowering
context compatible with the typing context (`Compat`), lowering the
form with the typing facts of `Typed` succeeds from every state with
`OutOk` and keeps it (`Succ`), and when the form's type is in the slice
its value has the lowered type of that slice type (`ValOk`). The forms
of `Typed.nodeF`, the call (a form of `Typed.node'`) and the mutual
induction that combines them are in `RvalueAt.lean`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

variable {X : ECtx} {Y : Typed.Ctx} {fl : Bool}

/-- The induction hypothesis for an operand. -/
abbrev IH (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) (fl : Bool) : Prop :=
  Typed.expr Y e fl = true → Succ (rvalue X e fl) (ValOk e.ty)

abbrev IHL (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) (fl : Bool) : Prop :=
  Typed.lvalue Y e fl = true → Succ (lvalue X e fl) (fun _ => True)

theorem node_intConst (hc : Compat X Y) {ty : QualType} {v : Int} (h : Typed.node' Y ty (.intConst v) fl = true) :
    Succ (rvalueNode X ty (.intConst v) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := slice_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOf' hc.T hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOk_sty hk _)

theorem node_sizeofType (hc : Compat X Y) {ty : QualType} {t} {v : Nat} {e} (h : Typed.node' Y ty (.sizeofType t v e) fl = true) :
    Succ (rvalueNode X ty (.sizeofType t v e) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := slice_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOf' hc.T hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOk_sty hk _)

theorem node_alignofType (hc : Compat X Y) {ty : QualType} {t} {v : Nat} {e} (h : Typed.node' Y ty (.alignofType t v e) fl = true) :
    Succ (rvalueNode X ty (.alignofType t v e) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := slice_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOf' hc.T hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOk_sty hk _)

/-- The right operand of `op` (`Typed.rightOk`): of an integer type, the
left operand's unless `op` is a shift. -/
theorem rightOk_ty {op : ArithOp} {a b : Ast.Expr} {ka : IntKind} (ha : Slice.QualType.slice? a.ty = some (.int ka))
    (h : Typed.rightOk op a b = true) :
    ∃ kb, Slice.QualType.slice? b.ty = some (.int kb) ∧ (shiftOf op = none → kb = ka) := by
  cases op
  case shl | shr =>
    obtain ⟨kb, hkb⟩ := intTy_of h
    exact ⟨kb, hkb, fun h' => by simp [shiftOf] at h'⟩
  all_goals
    simp only [Typed.rightOk, beq_iff_eq] at h
    exact ⟨ka, (h.trans ha : _), fun _ => rfl⟩

theorem node_arith {fe : Bool} {ty : QualType} {op k a b} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.arith op k a b fe) fl = true) : Succ (rvalueNode X ty (.arith op k a b fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, ha, hb, hia, hib, hty⟩ := h
  obtain ⟨ka, hka⟩ := intTy_of hia
  obtain ⟨kb, hkb, hkb'⟩ := rightOk_ty hka hib
  have hk' : Typed.arithOk k (some (.int ka)) = true := by
    rw [← hka]; exact hk
  -- With the flag, an integer left operand takes the integer arithmetic.
  cases fl <;> rw [rvalueNode] <;>
  · refine Succ.bindVal (iha ha) hka fun ⟨ta, ea⟩ hva => ?_
    refine Succ.bindVal (ihb hb) hkb fun vb hvb => ?_
    dsimp only at hva; subst hva; dsimp only [sty_intK]
    refine Succ.bind (succ_checkKind' hka hk') fun _ _ => ?_
    refine Succ.bind (succ_arithExpr op rfl (isIntSty_sty ka) (hvb ▸ isIntSty_sty kb)
      (fun hs => by rw [hvb, hkb' hs]; rfl)) fun e he => ?_
    exact Succ.map (succ_setFresh e) fun r hr => valOk_some fun τ hτ => by
      rw [hty, Typed.tyOf, hka] at hτ; cases hτ; exact hr.trans he

theorem node_convLvalue {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {e} (ih : IHL X Y e fl)
    (h : Typed.node' Y ty (.conv .lvalue e cf fe rp) fl = true) : Succ (rvalueNode X ty (.conv .lvalue e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalar_of hs
  have hτ' : Slice.QualType.slice? ty = some τ := hty.trans hτ
  rw [rvalueNode]
  refine Succ.bind (ih hl) fun _ _ => ?_
  refine Succ.bind (succ_styOf' hc.T hτ') fun t ht => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (slice_nonvol hτ)) fun _ _ => ?_
  subst ht
  exact Succ.pure (valOk_sty hτ' _)

theorem valOk_congr {ty ty' : QualType} {r : Option AExpr}
    (h : Slice.QualType.slice? ty' = Slice.QualType.slice? ty) (hr : ValOk ty r) : ValOk ty' r :=
  fun τ hτ => hr τ (h ▸ hτ)

theorem node_convArray {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IHL X Y e fl)
    (h : Typed.node' Y ty (.conv .arrayDecay e cf fe rp) fl = true) : Succ (rvalueNode X ty (.conv .arrayDecay e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOk_ptr h.2 _)

/-- A function designator decays to its address (fn-ptr F3a), as an
array does. -/
theorem node_convFun {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IHL X Y e fl)
    (h : Typed.node' Y ty (.conv .functionDecay e cf fe rp) fl = true) :
    Succ (rvalueNode X ty (.conv .functionDecay e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1.1.1) fun _ _ => Succ.pure (valOk_fnPtr h.1.2 _)

theorem node_convVoid {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.conv .toVoid e cf fe rp) fl = true) : Succ (rvalueNode X ty (.conv .toVoid e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOk_none (slice_void h.2))

theorem node_convNull {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.conv .nullToPointer e cf fe rp) fl = true) :
    Succ (rvalueNode X ty (.conv .nullToPointer e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  refine Succ.bind (ih h.1.1) fun r _ => ?_
  match r with
  | some ⟨.ptr, _⟩ => exact Succ.pure (valOk_ptrFn h.2 _)
  | some ⟨.int _ _, _⟩ => exact Succ.pure (valOk_ptrFn h.2 _)
  | some ⟨.flt _, _⟩ => exact Succ.pure (valOk_ptrFn h.2 _)
  | none => exact Succ.pure (valOk_ptrFn h.2 _)

theorem node_convPtr {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.conv .pointerToPointer e cf fe rp) fl = true) :
    Succ (rvalueNode X ty (.conv .pointerToPointer e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨he, h⟩ := h
  rw [rvalueNode]
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨τ, hτ⟩ := ptr_of h.1
    refine Succ.bindVal (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ => Succ.pure ?_
    rcases Bool.or_eq_true_iff.1 h.2 with hty | hty
    · exact valOk_ptr hty _
    · exact valOk_voidPtr hty _
  · -- Between two pointers to functions (fn-ptr F3b-i).
    simp only [Bool.and_eq_true] at h
    obtain ⟨τ, hτ⟩ := fnPtr_of h.1
    exact Succ.bindVal (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ =>
      Succ.pure (valOk_fnPtr h.2 _)

theorem node_convPtrInt {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.conv .pointerToInt e cf fe rp) fl = true) :
    Succ (rvalueNode X ty (.conv .pointerToInt e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hp, hint, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hp
  obtain ⟨k, hk⟩ := slice_intTy hint
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ => ?_
  refine Succ.bind (succ_styOf' hc.T hk) fun t ht => ?_
  subst ht
  cases k <;> exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ =>
    Succ.pure (valOk_sty hk _)

theorem node_convIntPtr {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.conv .intToPointer e cf fe rp) fl = true) :
    Succ (rvalueNode X ty (.conv .intToPointer e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hint, hty⟩ := h
  obtain ⟨k, hk⟩ := intTy_of hint
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hk fun v hv => Succ.bind (succ_asInt' (hv ▸ isIntSty_sty k)) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_ptr hty _)

theorem node_convInt {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {k e} (ih : IH X Y e fl) (hk : Typed.intConv k = true)
    (h : Typed.node' Y ty (.conv k e cf fe rp) fl = true) : Succ (rvalueNode X ty (.conv k e cf fe rp) fl) (ValOk ty) := by
  have key : Typed.expr Y e fl = true ∧ ((Typed.isIntTy e = true ∧ Typed.qIsIntTy ty = true) ∨
      (Typed.isPtr e = true ∧ Typed.qIsPtr ty = true ∧ Slice.QualType.slice? ty = Typed.tyOf e)) := by
    have h' : Typed.expr Y e fl = true ∧ ((Typed.isIntTy e = true ∧ Typed.qIsIntTy ty = true ∧
        Typed.qIsBool ty = false) ∨ Slice.identityPtrCast k e.ty ty = true) := by
      cases k <;> simp_all [Typed.node', Typed.intConv, and_assoc]
    refine ⟨h'.1, ?_⟩
    rcases h'.2 with ⟨ha, hb, -⟩ | hid
    · exact Or.inl ⟨ha, hb⟩
    · obtain ⟨-, ⟨τ, hτ⟩, hd, -⟩ := identityPtrCast_spec hid
      have hnf := identityPtrCast_notFn hid
      have hτf : ∀ r ps, τ ≠ .fn r ps := fun r ps h => hnf r ps (h ▸ hτ)
      refine Or.inr ⟨?_, ?_, by simp [Typed.tyOf, hd]⟩
      · cases τ <;> simp_all [Typed.isPtr, Typed.tyOf]
      · cases τ <;> simp_all [Typed.qIsPtr]
  -- With the flag, neither type is floating: the integer conversion, or
  -- the identity pointer cast.
  obtain ⟨he, hint | ⟨hp, hpty, hty⟩⟩ := key
  · obtain ⟨ke, hke⟩ := intTy_of hint.1
    obtain ⟨kt, hkt⟩ := slice_intTy hint.2
    cases fl <;> cases k <;> simp [Typed.intConv] at hk <;> rw [rvalueNode] <;> first
      | (refine Succ.bindVal (ih he) hke fun ⟨t, x⟩ hv => ?_
         dsimp only at hv; subst hv
         refine Succ.bind (succ_styOf' hc.T hkt) fun t ht => ?_
         subst ht; dsimp only [sty_intK]
         exact Succ.map (succ_convFresh (isIntSty_sty ke) (isIntSty_sty kt)) fun r hr =>
           valOk_some fun τ hτ => by rw [hkt] at hτ; cases hτ; exact hr)
      | (intro h; exact nomatch h)
  · obtain ⟨τ, hτ⟩ := ptr_of hp
    have hτ' : Slice.QualType.slice? ty = some (.ptr τ) := hty.trans hτ
    cases fl <;> cases k <;> simp [Typed.intConv] at hk <;> rw [rvalueNode] <;> first
      | (refine Succ.bindVal (ih he) hτ fun ⟨t, x⟩ hv => ?_
         dsimp only at hv; subst hv
         refine Succ.bind (succ_styOf' hc.T hτ') fun t ht => ?_
         subst ht; dsimp only [sty_ptr]
         exact Succ.pure (valOk_some fun τ'' h'' => by rw [hτ'] at h''; cases h''; rfl))
      | (intro h; exact nomatch h)

theorem node_unary {ty : QualType} {op k e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.unary op k e) fl = true) : Succ (rvalueNode X ty (.unary op k e) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, he, hi, hty⟩ := h
  obtain ⟨ke, hke⟩ := intTy_of hi
  have hk' : Typed.arithOk k (some (.int ke)) = true := by rw [← hke]; exact hk
  cases fl <;> cases op <;> rw [rvalueNode] <;>
  · refine Succ.bindVal (ih he) hke fun ⟨t, x⟩ hv => ?_
    dsimp only at hv; subst hv; dsimp only [sty_intK]
    refine Succ.bind (succ_asInt rfl) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
    simp only at hw hs
    subst hw hs
    refine Succ.bind (succ_checkKind' hke hk') fun _ _ => ?_
    exact Succ.map (succ_setFresh _) fun r hr => valOk_some fun τ hτ => by
      rw [hty, Typed.tyOf, hke] at hτ; cases hτ; exact hr

/-- The operand of a byte swap or bit count the typing accepts is
unsigned, of the builtin's width (`BitOps.widthOf`), and the result type
is the lowered expression's (`BitOps.bitExpr?`). -/
theorem bitBuiltinOk_spec {b : Builtin} {k : IntKind} {res : Option Ty}
    (h : Typed.bitBuiltinOk b (some (.int k)) res = true) :
    Target.x86_64_linux.isSigned k = false ∧ BitOps.widthOf b = some (kbits k).n ∧
      ∀ τ, res = some τ → sty τ = .int (BitOps.resTy b (kbits k)).1 (BitOps.resTy b (kbits k)).2 := by
  have hk : ∀ w, (w = 16 ∨ w = 32 ∨ w = 64) → Typed.bitOperandOk w (some (.int k)) = true →
      Target.x86_64_linux.isSigned k = false ∧ (kbits k).n = w := by
    intro w hw ho
    simp only [Typed.bitOperandOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨hok, hb⟩, hs⟩, hw'⟩ := ho
    subst hw'
    cases k <;> first | (revert hb hs hw; decide) | simp [Slice.intKindOk] at hok
  cases b with
  | bswap w =>
    simp only [Typed.bitBuiltinOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hw, ho⟩, hr⟩ := h
    have hw' : w = 16 ∨ w = 32 ∨ w = 64 := by omega
    obtain ⟨hs, hn⟩ := hk w hw' ho
    refine ⟨hs, ?_, ?_⟩
    · simp only [BitOps.widthOf, hn]; rcases hw' with h | h | h <;> simp [h]
    · intro τ hτ; rw [hr] at hτ; cases hτ; simp [sty, hs, BitOps.resTy]
  | clz w | ctz w | popcount w =>
    simp only [Typed.bitBuiltinOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hw, ho⟩, hr⟩ := h
    obtain ⟨hs, hn⟩ := hk w (by omega) ho
    refine ⟨hs, ?_, ?_⟩
    · simp only [BitOps.widthOf, hn]; rcases hw with h | h <;> simp [h]
    · intro τ hτ; rw [hr] at hτ; cases hτ; rfl
  | _ => simp [Typed.bitBuiltinOk] at h

/-- `va_start(ap, parmN)` and `va_end(ap)` (varargs-defs PR 1b): the
pointer, then the instruction; no value. -/
theorem node_va {nm : String} {fe : Bool} {ty : QualType} {b e} (ih : IH X Y e fl) (hb : b = .vaStart ∨ b = .vaEnd)
    (h : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl = true) : Succ (rvalueNode X ty (.builtin b ⟨[e]⟩ nm fe) fl) (ValOk ty) := by
  rcases hb with rfl | rfl <;>
  · simp only [Typed.node', Bool.and_eq_true] at h
    obtain ⟨⟨he, hp⟩, hv⟩ := h
    obtain ⟨τ, hτ⟩ := ptr_of hp
    rw [rvalueNode]
    exact Succ.bindVal (ih he) hτ fun v hv' => Succ.bind (succ_asTy hv') fun _ _ =>
      Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_none (slice_void hv))

theorem node_builtin {nm : String} {fe : Bool} {ty : QualType} {b e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl = true) : Succ (rvalueNode X ty (.builtin b ⟨[e]⟩ nm fe) fl) (ValOk ty) := by
  by_cases hva : b = .vaStart ∨ b = .vaEnd
  · exact node_va ih hva h
  have hT : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl =
      (Typed.expr Y e fl false false && Typed.bitBuiltinOk b (Typed.tyOf e false) (Slice.QualType.slice? ty)) := by
    cases b <;> simp_all [Typed.node']
  rw [hT] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨he, hb⟩ := h
  obtain ⟨k, hke⟩ := bitBuiltin_arg hb
  rw [hke] at hb
  obtain ⟨hs, hw, hr⟩ := bitBuiltinOk_spec hb
  rw [rvalueNode]
  all_goals try (rintro rfl; simp [BitOps.widthOf] at hw; done)
  refine Succ.bindVal (ih he) hke fun v hv => ?_
  refine Succ.bind (succ_asInt hv) fun ⟨w, s, x⟩ ⟨hw', hs'⟩ => ?_
  simp only at hw' hs'
  subst hw' hs'
  have hx : BitOps.bitExpr? b x = some ⟨.int (BitOps.resTy b (kbits k)).1 (BitOps.resTy b (kbits k)).2,
      .conv (BitOps.tree b (BitOps.lowBits x))⟩ := by
    simp only [BitOps.bitExpr?, hs, hw, and_self, ite_true]
  simp only [hx]
  exact Succ.map (succ_setFresh _) fun r hr' => valOk_some fun τ hτ => by
    rw [hr', hr τ hτ]

theorem setsFrom_stOk : ∀ (n : Nat) (es : List AExpr), ∀ st ∈ Overflow.setsFrom n es, StOk st
  | _, [], _, h => by simp [Overflow.setsFrom] at h
  | n, ⟨_, _⟩ :: es, st, h => by
    simp only [Overflow.setsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact stOk_instr
    · exact setsFrom_stOk (n + 1) es st h

theorem ovfCode_stOk {n es wk sk rk ep al} : ∀ st ∈ Overflow.code n es wk sk rk ep al, StOk st := by
  intro st h
  simp only [Overflow.code, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact setsFrom_stOk n es st h
  · exact stOk_instr

theorem node_overflow {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {o a b p} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (ihp : IH X Y p fl) (h : Typed.node' Y ty (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) fl = true) :
    Succ (rvalueNode X ty (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hp, hia, hib, hpp, hok, hty⟩ := h
  unfold Typed.ovfTargetOk at hok
  split at hok
  case h_2 => cases hok
  rename_i k pq hov
  simp only [beq_iff_eq] at hok
  obtain ⟨ka, hka⟩ := intTy_of hia
  obtain ⟨kb, hkb⟩ := intTy_of hib
  obtain ⟨τ, hτ⟩ := ptr_of hpp
  rw [rvalueNode]
  case x_2 => intro e he; simp at he
  simp only [hov]
  rw [if_neg (by rw [slice_nonvol hok]; simp)]
  refine Succ.bind (Q := fun vs => ∃ ea eb ep, vs = [⟨sty (.int ka), ea⟩, ⟨sty (.int kb), eb⟩, ⟨.ptr, ep⟩])
    ?_ fun vs hvs => ?_
  · show Succ (rvalueList X [a, b, p] fl) _
    rw [rvalueList]
    refine Succ.bindVal (iha ha) hka fun va hva => ?_
    refine Succ.bind (Q := fun vs => ∃ eb ep, vs = [⟨sty (.int kb), eb⟩, ⟨.ptr, ep⟩]) ?_ fun vs hvs => ?_
    · rw [rvalueList]
      refine Succ.bindVal (ihb hb) hkb fun vb hvb => ?_
      refine Succ.bind (Q := fun vs => ∃ ep, vs = [⟨.ptr, ep⟩]) ?_ fun vs hvs => ?_
      · rw [rvalueList]
        refine Succ.bindVal (ihp hp) hτ fun vp hvp => ?_
        refine Succ.bind (Q := fun vs => vs = []) (by rw [rvalueList]; exact Succ.pure rfl) fun vs hvs => ?_
        subst hvs
        obtain ⟨_, ep⟩ := vp; simp only at hvp; subst hvp
        exact Succ.pure ⟨ep, rfl⟩
      · obtain ⟨ep, rfl⟩ := hvs
        obtain ⟨_, eb⟩ := vb; simp only at hvb; subst hvb
        exact Succ.pure ⟨eb, ep, rfl⟩
    · obtain ⟨eb, ep, rfl⟩ := hvs
      obtain ⟨_, ea⟩ := va; simp only at hva; subst hva
      exact Succ.pure ⟨ea, eb, ep, rfl⟩
  obtain ⟨ea, eb, ep, rfl⟩ := hvs
  refine Succ.bind (succ_styOf' hc.T hok) fun t ht => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hok) fun al _ => ?_
  subst ht
  simp only [sty_intK]
  intro s hs
  have hes : ∃ es, Overflow.sets o ea eb (kbits k) (Target.x86_64_linux.isSigned k) s.next = some es := by
    cases o <;> exact ⟨_, rfl⟩
  obtain ⟨es, hes⟩ := hes
  have hsucc := succ_emitList (ovfCode_stOk (n := s.next) (es := es) (wk := kbits k)
    (sk := Target.x86_64_linux.isSigned k) (rk := Overflow.rkOff o) (ep := ep) (al := al))
    { s with next := s.next + es.length } hs
  obtain ⟨u, s', hrun, hok', -⟩ := hsucc
  refine ⟨some ⟨.int .b8 false, .temp ⟨s.next + es.length - 1⟩⟩, s', ?_, hok', valOk_bool hty _⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hes, StateT.run_modify, hrun]
  rfl

theorem memcpyPtrOk_eq {e : Ast.Expr} (h : Typed.memcpyPtrOk e = true) :
    ∃ e' cf fe rp t c l, e = .mk (.conv .pointerToPointer e' cf fe rp) t c l := by
  unfold Typed.memcpyPtrOk at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, rfl⟩
  · cases h

/-- A pointer converted to `void *`, as an operand of `__builtin_memcpy`:
its lowering's value is a pointer. -/
theorem rvalue_ptrConv_out {e : Ast.Expr} {cf fe : Bool} {rp} {t c l s r s'}
    (h : (rvalue X (.mk (.conv .pointerToPointer e cf fe rp) t c l) fl).run s = .ok (r, s')) : ∃ p, r = some ⟨.ptr, p⟩ := by
  rw [rvalue, rvalueNode] at h
  obtain ⟨_, _, _, k₁⟩ := run_bind h
  obtain ⟨_, _, _, k₂⟩ := run_bind k₁
  obtain ⟨p, _, _, k₃⟩ := run_bind k₂
  exact ⟨p, (run_pure k₃).1⟩

theorem succ_memcpyPtr {a : Ast.Expr} (ih : IH X Y a fl) (ha : Typed.expr Y a fl = true)
    (hm : Typed.memcpyPtrOk a = true) : Succ (rvalue X a fl) (fun r => ∃ p, r = some ⟨.ptr, p⟩) := by
  obtain ⟨e, cf, fe, rp, t, c, l, rfl⟩ := memcpyPtrOk_eq hm
  intro s hs
  obtain ⟨r, s', hr, ho, -⟩ := ih ha s hs
  exact ⟨r, s', hr, ho, rvalue_ptrConv_out hr⟩

theorem node_memcpy {nm : String} {fe : Bool} {ty : QualType} {a b k : Ast.Expr} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.builtin .memcpy ⟨[a, b, k]⟩ nm fe) fl = true) :
    Succ (rvalueNode X ty (.builtin .memcpy ⟨[a, b, k]⟩ nm fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, -, hma, hmb, hlen, hty⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlen
  rw [rvalueNode]
  simp only [hv]
  refine Succ.bind (succ_memcpyPtr iha ha hma) fun r hr => ?_
  obtain ⟨pd, rfl⟩ := hr
  refine Succ.bind (Succ.pure (P := fun w : AExpr => w.1 = .ptr) rfl) fun w hw => ?_
  refine Succ.bind (succ_asTy hw) fun _ _ => ?_
  refine Succ.bind (succ_memcpyPtr ihb hb hmb) fun r hr => ?_
  obtain ⟨ps, rfl⟩ := hr
  refine Succ.bind (Succ.pure (P := fun w : AExpr => w.1 = .ptr) rfl) fun w hw => ?_
  refine Succ.bind (succ_asTy hw) fun _ _ => ?_
  exact Succ.bind (succ_emitI _) fun _ _ =>
    Succ.pure (valOk_voidPtr hty _)

/-- A builtin with three operands: an overflow-checking one or `memcpy`. -/
theorem node_three {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {bi a b p} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (ihp : IH X Y p fl) (h : Typed.node' Y ty (.builtin bi ⟨[a, b, p]⟩ nm fe) fl = true) :
    Succ (rvalueNode X ty (.builtin bi ⟨[a, b, p]⟩ nm fe) fl) (ValOk ty) := by
  cases bi
  case overflow o => exact node_overflow hc iha ihb ihp h
  case memcpy => exact node_memcpy iha ihb h
  all_goals simp [Typed.node'] at h

theorem node_unreachable {nm : String} {fe : Bool} {ty : QualType} {b}
    (h : Typed.node' Y ty (.builtin b ⟨[]⟩ nm fe) fl = true) : Succ (rvalueNode X ty (.builtin b ⟨[]⟩ nm fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨hb, hv⟩ := h
  cases b <;> try cases hb
  all_goals rw [rvalueNode]
  all_goals first
    | exact Succ.pure (valOk_none (slice_void hv))
    | exact Succ.bind (succ_emit _ ⟨fun _ _ => rfl, rfl, rfl, rfl⟩) fun _ _ => Succ.pure (valOk_none (slice_void hv))

theorem node_logNot {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.logNot e) fl = true) : Succ (rvalueNode X ty (.logNot e) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalar_of hs
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hτ fun v hv => ?_
  refine Succ.bind (succ_condOf (hv ▸ sty_scalar τ)) fun _ _ => ?_
  exact Succ.map (succ_setFresh _) fun r hr => valOk_some fun τ hτ => by
    rw [slice_int hty] at hτ; cases hτ; exact hr

/-- A conversion to `_Bool`: as `!`, on the truth value of its operand
(`condOf`). -/
theorem node_toBool {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl)
    (h : Typed.node' Y ty (.conv .toBool e cf fe rp) fl = true) : Succ (rvalueNode X ty (.conv .toBool e cf fe rp) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalar_of hs
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hτ fun v hv => ?_
  refine Succ.bind (succ_condOf (hv ▸ sty_scalar τ)) fun _ _ => ?_
  exact Succ.map (succ_setFresh _) fun r hr => valOk_some fun τ hτ => by
    rw [slice_bool hty] at hτ; cases hτ; exact hr

theorem node_cmpPtr {fe : Bool} {ty : QualType} {op a b} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.cmp op .pointer a b fe) fl = true) : Succ (rvalueNode X ty (.cmp op .pointer a b fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hp, hty⟩ := h
  obtain ⟨⟨τa, hτa⟩, ⟨τb, hτb⟩⟩ : (∃ τ, Slice.QualType.slice? a.ty = some (.ptr τ)) ∧
      ∃ τ, Slice.QualType.slice? b.ty = some (.ptr τ) := by
    rcases Bool.or_eq_true_iff.1 hp with hp | hp
    · have hp := Bool.and_eq_true_iff.1 hp
      exact ⟨ptr_of hp.1, ptr_of hp.2⟩
    · have hp := Bool.and_eq_true_iff.1 hp
      exact ⟨fnPtr_of (Bool.and_eq_true_iff.1 hp.1).2, fnPtr_of hp.2⟩
  rw [rvalueNode]
  refine Succ.bindVal (iha ha) hτa fun va hva => Succ.bind (succ_asTy hva) fun _ _ => ?_
  refine Succ.bindVal (ihb hb) hτb fun vb hvb => Succ.bind (succ_asTy hvb) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_int hty _)

theorem node_cmpInt {fe : Bool} {ty : QualType} {op k a b} (hk : k ≠ .pointer) (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.cmp op k a b fe) fl = true) : Succ (rvalueNode X ty (.cmp op k a b fe) fl) (ValOk ty) := by
  have key : Typed.expr Y a fl = true ∧ Typed.expr Y b fl = true ∧ Typed.isIntTy a = true ∧
      Typed.tyOf b = Typed.tyOf a ∧ Typed.qIsInt ty = true := by
    cases k <;> simp_all [Typed.node']
  obtain ⟨ha, hb, hia, hib, hty⟩ := key
  obtain ⟨ka, hka⟩ := intTy_of hia
  -- With the flag, an integer left operand takes the integer comparison.
  cases fl <;> rw [rvalueNode] <;> first
    | exact fun h => hk h
    | (refine Succ.bindVal (iha ha) hka fun ⟨ta, ea⟩ hva => ?_
       refine Succ.bindVal (ihb hb) (hib.trans hka) fun vb hvb => ?_
       dsimp only at hva; subst hva; dsimp only [sty_intK]
       refine Succ.bind (succ_asInt rfl) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
       simp only at hw hs
       subst hw hs
       refine Succ.bind (succ_asTy hvb) fun _ _ => ?_
       exact Succ.map (succ_setFresh _) fun r hr => valOk_some fun τ hτ => by
         rw [slice_int hty] at hτ; cases hτ; exact hr)

theorem node_ptrAdd {ty : QualType} {p i sz sub} (ihp : IH X Y p fl) (ihi : IH X Y i fl)
    (h : Typed.node' Y ty (.ptrAdd p i sz sub) fl = true) : Succ (rvalueNode X ty (.ptrAdd p i sz sub) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨hp, hi, hpp, hii, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hpp
  rw [rvalueNode]
  refine Succ.bindVal (ihp hp) hτ fun vp hvp => Succ.bind (succ_asTy hvp) fun _ _ => ?_
  obtain ⟨ki, hki⟩ := intTy_of hii
  refine Succ.bindVal (ihi hi) hki fun vi hvi => ?_
  exact Succ.bind (succ_ptrAddFresh (hvi ▸ isIntSty_sty ki) sz sub) fun _ _ => Succ.pure (valOk_ptr hty _)

/-- Pointer subtraction: both pointers, one `ptrDiff`, its `Sty.offset`
result taken at `ptrdiff_t` (`long`), which is `Sty.offset`. -/
theorem node_ptrDiff (hc : Compat X Y) {ty : QualType} {a b sz} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.ptrDiff a b sz) fl = true) : Succ (rvalueNode X ty (.ptrDiff a b sz) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨ha, hb, hpa, hpb, hty, -⟩ := h
  obtain ⟨τa, hτa⟩ := ptr_of hpa
  obtain ⟨τb, hτb⟩ := ptr_of hpb
  rw [rvalueNode]
  refine Succ.bindVal (iha ha) hτa fun va hva => Succ.bind (succ_asTy hva) fun _ _ => ?_
  refine Succ.bindVal (ihb hb) hτb fun vb hvb => Succ.bind (succ_asTy hvb) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (succ_styOf' hc.T hty) fun t ht => ?_
  subst ht
  refine Succ.bind (succ_asTy rfl) fun _ _ => Succ.pure (valOk_some fun τ hτ => ?_)
  rw [hty] at hτ; cases hτ; rfl

theorem node_logAnd {ty : QualType} {a b} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.logAnd a b) fl = true) : Succ (rvalueNode X ty (.logAnd a b) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hsa, hsb, hty⟩ := h
  obtain ⟨τa, hτa⟩ := scalar_of hsa
  obtain ⟨τb, hτb⟩ := scalar_of hsb
  rw [rvalueNode]
  refine Succ.bindVal (iha ha) hτa fun va hva => Succ.bind (succ_condOf (hva ▸ sty_scalar τa)) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun x _ => ?_
  refine Succ.bind (succ_sub' (P := fun _ => True)
    (Succ.bindVal (ihb hb) hτb fun vb hvb => succ_truthInto (hvb ▸ sty_scalar τb))) fun r hr => ?_
  exact Succ.bind (succ_emit _ (by first | exact stOk_ite hr.2 stOk_instr | exact stOk_ite stOk_instr hr.2))
    fun _ _ => Succ.pure (valOk_int hty _)

theorem node_logOr {ty : QualType} {a b} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.logOr a b) fl = true) : Succ (rvalueNode X ty (.logOr a b) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hsa, hsb, hty⟩ := h
  obtain ⟨τa, hτa⟩ := scalar_of hsa
  obtain ⟨τb, hτb⟩ := scalar_of hsb
  rw [rvalueNode]
  refine Succ.bindVal (iha ha) hτa fun va hva => Succ.bind (succ_condOf (hva ▸ sty_scalar τa)) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun x _ => ?_
  refine Succ.bind (succ_sub' (P := fun _ => True)
    (Succ.bindVal (ihb hb) hτb fun vb hvb => succ_truthInto (hvb ▸ sty_scalar τb))) fun r hr => ?_
  exact Succ.bind (succ_emit _ (by first | exact stOk_ite hr.2 stOk_instr | exact stOk_ite stOk_instr hr.2))
    fun _ _ => Succ.pure (valOk_int hty _)

theorem node_comma {ty : QualType} {a b} (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.comma a b) fl = true) : Succ (rvalueNode X ty (.comma a b) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨ha, hb, ⟨hv, -⟩ | ⟨-, hty⟩⟩ := h
  · rw [rvalueNode]
    exact Succ.bind (iha ha) fun _ _ => Succ.mono (ihb hb) fun _ _ => fun τ hτ => by
      rw [slice_void hv] at hτ; cases hτ
  · rw [rvalueNode]
    exact Succ.bind (iha ha) fun _ _ => Succ.mono (ihb hb) fun _ hr => valOk_congr hty.symm hr

theorem node_cond (hc : Compat X Y) {ty : QualType} {c a b} (ihc : IH X Y c fl) (iha : IH X Y a fl) (ihb : IH X Y b fl)
    (h : Typed.node' Y ty (.cond c a b) fl = true) : Succ (rvalueNode X ty (.cond c a b) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hcc, hsc, ha, hb, ⟨hv, -, -⟩ | ⟨hs, hta, htb⟩⟩ := h
  · obtain ⟨τc, hτc⟩ := scalar_of hsc
    have hvoid := slice_void hv
    obtain ⟨t, qs, w⟩ := ty
    cases t <;> simp [Slice.isVoidTy] at hv
    rw [rvalueNode]
    refine Succ.bindVal (ihc hcc) hτc fun vc hvc => Succ.bind (succ_condOf (hvc ▸ sty_scalar τc)) fun _ _ => ?_
    refine Succ.bind (succ_sub' (iha ha)) fun ra hra => Succ.bind (succ_sub' (ihb hb)) fun rb hrb => ?_
    exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure (valOk_none hvoid)
  · obtain ⟨τc, hτc⟩ := scalar_of hsc
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    rw [hτ] at hta htb
    have hst := styOf?_slice hτ
    rw [rvalueNode]
    refine Succ.bindVal (ihc hcc) hτc fun vc hvc => Succ.bind (succ_condOf (hvc ▸ sty_scalar τc)) fun _ _ => ?_
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;>
    · dsimp only [QualType.ty]
      refine Succ.bind (succ_styOf' hc.T hτ) fun t ht => ?_
      subst ht
      refine Succ.bind (succ_fresh _) fun _ _ => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindVal (iha ha) hta fun va hva =>
        Succ.bind (succ_asTy hva) fun _ _ => succ_emitI _)) fun ra hra => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindVal (ihb hb) htb fun vb hvb =>
        Succ.bind (succ_asTy hvb) fun _ _ => succ_emitI _)) fun rb hrb => ?_
      exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure (valOk_sty hτ _)

theorem node_addrOf {ty : QualType} {e} (ih : IHL X Y e fl)
    (h : Typed.node' Y ty (.addrOf e) fl = true) : Succ (rvalueNode X ty (.addrOf e) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  refine Succ.bind (ih h.1) fun _ _ => Succ.pure ?_
  rcases Bool.or_eq_true_iff.1 h.2 with h | h
  · exact valOk_ptr h _
  · -- Of a function designator (fn-ptr F3b-i).
    simp only [Bool.and_eq_true] at h
    exact valOk_fnPtr h.1.2 _

/-- A composite type has no slice type. -/
theorem slice_comp {q : QualType} {c : Nat} (h : q.ty = .composite c) : Slice.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at h; subst h
  simp [Slice.QualType.slice?, Slice.CType.slice?]

/-- **A typed structure assignment** `lv = e` (`Typed.aggAssignOk`): both
designators are typed. -/
theorem node'_assignAgg {Y : Typed.Ctx} {fl vo : Bool} {ty : QualType} {lv e : Ast.Expr} {cf fe : Bool} {rp}
    {rty : QualType} {c : ValueCat} {l : SrcPos} {k : Nat}
    (h : Typed.node' Y ty (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c l)) fl false vo = true)
    (hk : lv.ty.ty = .composite k) :
    Typed.lvalue Y lv fl false vo = true ∧ Typed.lvalue Y e fl false vo = true ∧
      Typed.aggAssignOk Y lv (.mk (.conv .lvalue e cf fe rp) rty c l) ty fl false vo = true := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h' | h'
  · exfalso
    obtain ⟨τ, hτ⟩ := scalarAt_of h'.1.1.1
    rw [sliceAt_comp hk] at hτ; cases hτ
  · obtain ⟨_, _, _, _, _, _, _, _, hr, -, -, -, -, -, -, hel, -⟩ := aggAssignOk_spec h'
    cases hr
    exact ⟨h.1, hel, h'⟩

/-- **A typed assignment of no structure or union** `lv = rv`: `Typed`'s
scalar facts (`Typed.aggAssignOk` asks a structure). -/
theorem node'_assignScalar {Y : Typed.Ctx} {fl : Bool} {ty : QualType} {lv rv : Ast.Expr}
    (h : Typed.node' Y ty (.assign lv rv) fl = true) (hk : ∀ k, lv.ty.ty ≠ .composite k) :
    Typed.lvalue Y lv fl = true ∧ Typed.isScalar lv = true ∧ Typed.expr Y rv fl = true ∧
      Typed.tyOf rv = Typed.tyOf lv ∧ Slice.QualType.slice? ty = Typed.tyOf lv := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with h' | h'
  · exact ⟨h.1, h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
  · obtain ⟨k, -, -, -, -, -, -, -, -, hl, -⟩ := aggAssignOk_spec h'
    exact absurd hl (hk k)

/-- `node'_assignScalar` at the flag `vol`. -/
theorem node'_assignScalarAt {Y : Typed.Ctx} {fl vo : Bool} {ty : QualType} {lv rv : Ast.Expr}
    (h : Typed.node' Y ty (.assign lv rv) fl false vo = true) (hk : ∀ k, lv.ty.ty ≠ .composite k) :
    Typed.lvalue Y lv fl false vo = true ∧ Typed.isScalar lv vo = true ∧ Typed.expr Y rv fl false vo = true ∧
      Typed.tyOf rv vo = Typed.tyOf lv vo ∧ Slice.QualType.sliceAt? vo ty = Typed.tyOf lv vo := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with h' | h'
  · exact ⟨h.1, h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
  · obtain ⟨k, -, -, -, -, -, -, -, -, hl, -⟩ := aggAssignOk_spec h'
    exact absurd hl (hk k)

/-- A lowered type is no structure or union. -/
theorem styOf?_noComp {T : Target} {t : CType} {fl : Bool} {s : Sty} (h : styOf? T t fl = some s) :
    ∀ k, t ≠ .composite k := by
  rintro k rfl; rw [styOf?_comp] at h; cases h

/-- The size a structure the slice assigns has (`Slice.copyOk`). -/
theorem copyOk_size {cs : Array Composite} {c : Nat} (h : Slice.copyOk cs c = true) :
    ∃ n, C.compSize cs c = some n ∧ 0 < n ∧ n ≤ Slice.maxCopySize := by
  unfold Slice.copyOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, h⟩, -⟩ := h
  split at h
  · rename_i n hn; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨n, hn, h⟩
  · cases h

theorem node_assign (hc : Compat X Y) {ty : QualType} {l r} (ihl : IHL X Y l fl) (ihr : IH X Y r fl)
    (ihe : ∀ e cf fe rp rty c lc, r = .mk (.conv .lvalue e cf fe rp) rty c lc → IHL X Y e fl)
    (h : Typed.node' Y ty (.assign l r) fl = true) : Succ (rvalueNode X ty (.assign l r) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hl, h | h⟩ := h
  · simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at h
    obtain ⟨hs, hr, hrl, hty⟩ := h
    obtain ⟨τ, hτ⟩ := scalar_of hs
    have hτr : Slice.QualType.slice? r.ty = some τ := hrl.trans hτ
    rw [rvalueNode_assign fun _ hcomp => by rw [slice_comp hcomp] at hτ; cases hτ]
    refine Succ.bind (ihl hl) fun _ _ => Succ.bind (succ_styOf' hc.T hτ) fun t ht => ?_
    subst ht
    refine Succ.bindVal (ihr hr) hτr fun v hv => Succ.bind (succ_asTy hv) fun _ _ => ?_
    refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => Succ.bind (succ_storeI _ _ _ _ (slice_nonvol hτ)) fun _ _ => ?_
    exact Succ.pure (valOk_sty (hty.trans hτ) _)
  · -- A structure assignment: the two designators' addresses, then the copy.
    unfold Typed.aggAssignOk at h
    split at h
    · rename_i e cf fe rp rty c lc
      split at h
      · rename_i k hk
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨he, hsh⟩, hok⟩ := h
        have hty : ty.ty = .composite k := by
          unfold Slice.aggAssignShape at hsh; rw [hk] at hsh; split at hsh
          · rename_i _ _ _ _ h1 h2 _ _; cases h2; simp only [Bool.and_eq_true, beq_iff_eq] at hsh
            rw [h1, hsh.1.1.1.1]
          · cases hsh
        obtain ⟨n, hn, -, -⟩ := copyOk_size hok
        rw [rvalueNode_assignAgg hk (by rw [hc.P]; exact hok) (aggAssignShape_nonvol hsh).1 (aggAssignShape_nonvol hsh).2]
        refine Succ.bind (ihl hl) fun _ _ => Succ.bind (ihe e cf fe rp rty c lc rfl he) fun _ _ => ?_
        rw [hk, C.objSize, hc.P, hn]
        exact Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_none (slice_comp hty))
      · cases h
    · cases h

theorem node_compoundAssign {fe : Bool} (hc : Compat X Y) {ty : QualType} {op k l r ct a b} (ihl : IHL X Y l fl) (ihr : IH X Y r fl)
    (h : Typed.node' Y ty (.compoundAssign op k l r ct a b fe) fl = true) :
    Succ (rvalueNode X ty (.compoundAssign op k l r ct a b fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, hl, hil, hr, hir, hct, hty, -⟩ := h
  obtain ⟨kl, hkl⟩ := intTy_of hil
  obtain ⟨kc, hkc⟩ := slice_intTy hct
  have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
  obtain ⟨kr, hkr, hkr'⟩ : ∃ kr, Slice.QualType.slice? r.ty = some (.int kr) ∧ (shiftOf op = none → kr = kc) := by
    cases op
    case shl | shr =>
      obtain ⟨kb, hkb⟩ := intTy_of hir
      exact ⟨kb, hkb, fun h' => by simp [shiftOf] at h'⟩
    all_goals
      simp only [Typed.rightOkC, beq_iff_eq] at hir
      exact ⟨kc, (hir.trans hkc : _), fun _ => rfl⟩
  -- With the flag, an integer computation type takes the integer arithmetic.
  cases fl <;> rw [rvalueNode] <;>
  · refine Succ.bind (ihl hl) fun _ _ => ?_
    refine Succ.bindVal (ihr hr) hkr fun vr hvr => ?_
    refine Succ.bind (succ_styOf' hc.T hkl) fun tl htl => ?_
    refine Succ.bind (succ_styOf' hc.T hkc) fun tc htc => ?_
    subst htl htc
    refine Succ.bind (succ_alignOfQ' hc.T hkl) fun _ _ => ?_
    refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (slice_nonvol hkl)) fun _ _ => ?_
    dsimp only [sty_intK]
    refine Succ.bind (succ_convFresh (isIntSty_sty kl) (isIntSty_sty kc)) fun y hy => ?_
    refine Succ.bind (succ_checkKind' hkc hk') fun _ _ => ?_
    refine Succ.bind (succ_arithExpr op hy (isIntSty_sty kc) (hvr ▸ isIntSty_sty kr)
      (fun hs => by rw [hvr, hkr' hs]; rfl)) fun e he => ?_
    refine Succ.bind (succ_setFresh e) fun z hz => ?_
    refine Succ.bind (succ_convFresh (hz.trans he ▸ isIntSty_sty kc) (isIntSty_sty kl)) fun z' hz' => ?_
    exact Succ.bind (succ_storeI _ _ _ _ (slice_nonvol hkl)) fun _ _ => Succ.pure (valOk_some fun τ hτ => by
      rw [hty, Typed.tyOf, hkl] at hτ; cases hτ; exact hz')

theorem node_ptrCompoundAssign (hc : Compat X Y) {ty : QualType} {l i sz sub} (ihl : IHL X Y l fl) (ihi : IH X Y i fl)
    (h : Typed.node' Y ty (.ptrCompoundAssign l i sz sub) fl = true) :
    Succ (rvalueNode X ty (.ptrCompoundAssign l i sz sub) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hpl, hi, hii, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hpl
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  obtain ⟨ki, hki⟩ := intTy_of hii
  refine Succ.bindVal (ihi hi) hki fun vi hvi => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (slice_nonvol hτ)) fun _ _ => ?_
  refine Succ.bind (succ_ptrAddFresh (hvi ▸ isIntSty_sty ki) sz sub) fun _ _ => Succ.bind (succ_storeI _ _ _ _ (slice_nonvol hτ)) fun _ _ => ?_
  exact Succ.pure (valOk_sty (τ := .ptr τ) (hty.trans hτ) _)

theorem node_incDec {fe : Bool} (hc : Compat X Y) {ty : QualType} {pre inc l k ct} (ihl : IHL X Y l fl)
    (h : Typed.node' Y ty (.incDec pre inc l k ct fe) fl = true) :
    Succ (rvalueNode X ty (.incDec pre inc l k ct fe) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, hl, hil, hct, hty, -⟩ := h
  obtain ⟨kl, hkl⟩ := intTy_of hil
  obtain ⟨kc, hkc⟩ := slice_intTy hct
  have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
  -- With the flag, an integer object takes the integer arithmetic.
  cases fl <;> rw [rvalueNode] <;>
  · refine Succ.bind (ihl hl) fun _ _ => ?_
    refine Succ.bind (succ_styOf' hc.T hkl) fun tl htl => ?_
    refine Succ.bind (succ_styOf' hc.T hkc) fun tc htc => ?_
    subst htl htc
    refine Succ.bind (succ_alignOfQ' hc.T hkl) fun _ _ => ?_
    refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (slice_nonvol hkl)) fun _ _ => ?_
    dsimp only [sty_intK]
    refine Succ.bind (succ_convFresh (isIntSty_sty kl) (isIntSty_sty kc)) fun y hy => ?_
    refine Succ.bind (succ_checkKind' hkc hk') fun _ _ => ?_
    refine Succ.bind (succ_asInt hy) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
    simp only at hw hs
    subst hw hs
    refine Succ.bind (succ_setFresh _) fun z hz => ?_
    refine Succ.bind (succ_convFresh (hz ▸ isIntSty_int _ _) (isIntSty_sty kl)) fun z' hz' => ?_
    refine Succ.bind (succ_storeI _ _ _ _ (slice_nonvol hkl)) fun _ _ => Succ.pure (valOk_some fun τ hτ => ?_)
    rw [hty, Typed.tyOf, hkl] at hτ; cases hτ
    cases pre
    · rfl
    · exact hz'

theorem node_ptrIncDec (hc : Compat X Y) {ty : QualType} {pre inc l sz} (ihl : IHL X Y l fl)
    (h : Typed.node' Y ty (.ptrIncDec pre inc l sz) fl = true) :
    Succ (rvalueNode X ty (.ptrIncDec pre inc l sz) fl) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hpl, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hpl
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (slice_nonvol hτ)) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  exact Succ.bind (succ_storeI _ _ _ _ (slice_nonvol hτ)) fun _ _ => Succ.pure (valOk_sty (τ := .ptr τ) (hty.trans hτ) _)

theorem callee_inv {e : Ast.Expr} (h : Typed.callee Y e = true) :
    ∃ f t c l cf fe rp t' c' l', e = .mk (.conv .functionDecay (.mk (.var (.global f)) t c l) cf fe rp) t' c' l' ∧
      (C.declLinkage Y.P f).isSome = true := by
  unfold Typed.callee at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

/-- A typed expression that is a named function's decay names a symbol
with a linkage in the unit (`C.declLinkage`); that its declaration is a
function's the frontend-typed path establishes separately. -/
theorem expr_direct_link {f t c l cf fe rp t' c' l'}
    (h : Typed.expr Y (.mk (.conv .functionDecay (.mk (.var (.global f)) t c l) cf fe rp) t' c' l') fl = true) :
    (C.declLinkage Y.P f).isSome = true := by
  cases fl
  · simp only [Typed.expr, Typed.node', Typed.lvalue, Bool.and_eq_true] at h; exact h.1.1.1
  · simp only [Typed.expr] at h
    split at h
    · simp +decide [Typed.nodeF, Slice.fltConvOk] at h
    · simp only [Typed.node', Typed.lvalue, Bool.and_eq_true] at h; exact h.1.1.1

theorem lvalue_var_local (hc : Compat X Y) {x t c l} (h : Typed.lvalue Y (.mk (.var (.local x)) t c l) fl = true) :
    Succ (lvalue X (.mk (.var (.local x)) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.slot x h)
  rw [lvalue, lvalueNode, hs]
  exact Succ.pure trivial

theorem lvalue_var_global (hc : Compat X Y) {g t c l} (h : Typed.lvalue Y (.mk (.var (.global g)) t c l) fl = true) :
    Succ (lvalue X (.mk (.var (.global g)) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  rw [lvalue, lvalueNode]
  exact Succ.bind (succ_symRef hc h) fun _ _ => Succ.pure trivial

theorem lvalue_str (hc : Compat X Y) {s t c l} (h : Typed.lvalue Y (.mk (.stringLit s) t c l) fl = true) :
    Succ (lvalue X (.mk (.stringLit s) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  rw [lvalue, lvalueNode, hc.P, if_pos h]
  exact Succ.pure trivial

theorem lvalue_deref {sb : Bool} {e t c l} (ih : IH X Y e fl) (h : Typed.lvalue Y (.mk (.deref e sb) t c l) fl = true) :
    Succ (lvalue X (.mk (.deref e sb) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue, Bool.and_eq_true] at h
  obtain ⟨τ, hτ⟩ := ptrOrFn_of h.2
  rw [lvalue, lvalueNode]
  exact Succ.bindVal (ih h.1) hτ fun v hv => Succ.mono (succ_asTy hv) fun _ _ => trivial

theorem lvalue_member (hc : Compat X Y) {e c i t cat l} (ih : IHL X Y e fl)
    (h : Typed.lvalue Y (.mk (.member e c i) t cat l) fl = true) :
    Succ (lvalue X (.mk (.member e c i) t cat l) fl) (fun _ => True) := by
  simp only [Typed.lvalue, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, -⟩, hm⟩ := h
  unfold Typed.memberOk at hm
  rw [← hc.P] at hm
  rw [lvalue, lvalueNode]
  refine Succ.bind (ih he) fun _ _ => ?_
  split
  · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial
  · rename_i hn; rw [hn] at hm; cases hm

end VerifiedCC.Proof.Lower
