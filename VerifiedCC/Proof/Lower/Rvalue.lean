/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Lower.CodeRun

/-!
# The lowering of `Typed` expressions succeeds

One lemma per expression form, from the success of its operands
(`node_*`), and the mutual induction over expressions that combines
them (`rvalue_succ`, `lvalue_succ`, `list_succ`): in a lowering context
compatible with the typing context (`Compat`), lowering an expression
with the typing facts of `Typed` succeeds from every state, with a
value of the lowered type of its slice type (`ValOk`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

variable {X : ECtx} {Y : Typed.Ctx}

/-- The induction hypothesis for an operand. -/
abbrev IH (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) : Prop :=
  Typed.expr Y e = true → Succ (rvalue X e) (ValOk e.ty)

abbrev IHL (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) : Prop :=
  Typed.lvalue Y e = true → Succ (lvalue X e) (fun _ => True)

theorem node_intConst (hc : Compat X Y) {ty : QualType} {v : Int} (h : Typed.node' Y ty (.intConst v) = true) :
    Succ (rvalueNode X ty (.intConst v)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := slice_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOf' hc.T hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOk_sty hk _)

theorem node_sizeofType (hc : Compat X Y) {ty : QualType} {t} {v : Nat} (h : Typed.node' Y ty (.sizeofType t v) = true) :
    Succ (rvalueNode X ty (.sizeofType t v)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := slice_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOf' hc.T hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOk_sty hk _)

theorem node_alignofType (hc : Compat X Y) {ty : QualType} {t} {v : Nat} (h : Typed.node' Y ty (.alignofType t v) = true) :
    Succ (rvalueNode X ty (.alignofType t v)) (ValOk ty) := by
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

theorem node_arith {fe : Bool} {ty : QualType} {op k a b} (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.arith op k a b fe) = true) : Succ (rvalueNode X ty (.arith op k a b fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, ha, hb, hia, hib, hty⟩ := h
  obtain ⟨ka, hka⟩ := intTy_of hia
  obtain ⟨kb, hkb, hkb'⟩ := rightOk_ty hka hib
  have hk' : Typed.arithOk k (some (.int ka)) = true := by
    rw [← hka]; exact hk
  rw [rvalueNode]
  refine Succ.bindVal (iha ha) hka fun va hva => ?_
  refine Succ.bindVal (ihb hb) hkb fun vb hvb => ?_
  rw [hva]
  refine Succ.bind (succ_checkKind' hka hk') fun _ _ => ?_
  refine Succ.bind (succ_arithExpr op hva (isIntSty_sty ka) (hvb ▸ isIntSty_sty kb)
    (fun hs => by rw [hvb, hkb' hs])) fun e he => ?_
  exact Succ.map (succ_setFresh e) fun r hr => valOk_some fun τ hτ => by
    rw [hty, Typed.tyOf, hka] at hτ; cases hτ; exact hr.trans he

theorem node_convLvalue {cf fe : Bool} (hc : Compat X Y) {ty : QualType} {e} (ih : IHL X Y e)
    (h : Typed.node' Y ty (.conv .lvalue e cf fe) = true) : Succ (rvalueNode X ty (.conv .lvalue e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalar_of hs
  have hτ' : Slice.QualType.slice? ty = some τ := hty.trans hτ
  rw [rvalueNode]
  refine Succ.bind (ih hl) fun _ _ => ?_
  refine Succ.bind (succ_styOf' hc.T hτ') fun t ht => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  subst ht
  exact Succ.pure (valOk_sty hτ' _)

theorem valOk_congr {ty ty' : QualType} {r : Option AExpr}
    (h : Slice.QualType.slice? ty' = Slice.QualType.slice? ty) (hr : ValOk ty r) : ValOk ty' r :=
  fun τ hτ => hr τ (h ▸ hτ)

theorem node_convArray {cf fe : Bool} {ty : QualType} {e} (ih : IHL X Y e)
    (h : Typed.node' Y ty (.conv .arrayDecay e cf fe) = true) : Succ (rvalueNode X ty (.conv .arrayDecay e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOk_ptr h.2 _)

theorem node_convVoid {cf fe : Bool} {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.conv .toVoid e cf fe) = true) : Succ (rvalueNode X ty (.conv .toVoid e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOk_none (slice_void h.2))

theorem node_convNull {cf fe : Bool} {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.conv .nullToPointer e cf fe) = true) :
    Succ (rvalueNode X ty (.conv .nullToPointer e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  refine Succ.bind (ih h.1.1) fun r _ => ?_
  match r with
  | some ⟨.ptr, _⟩ => exact Succ.pure (valOk_ptr h.2 _)
  | some ⟨.int _ _, _⟩ => exact Succ.pure (valOk_ptr h.2 _)
  | some ⟨.flt _, _⟩ => exact Succ.pure (valOk_ptr h.2 _)
  | none => exact Succ.pure (valOk_ptr h.2 _)

theorem node_convPtr {cf fe : Bool} {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.conv .pointerToPointer e cf fe) = true) :
    Succ (rvalueNode X ty (.conv .pointerToPointer e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hp, hty⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hp
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ => Succ.pure ?_
  rcases Bool.or_eq_true_iff.1 hty with hty | hty
  · exact valOk_ptr hty _
  · exact valOk_voidPtr hty _

theorem node_convPtrInt {cf fe : Bool} (hc : Compat X Y) {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.conv .pointerToInt e cf fe) = true) :
    Succ (rvalueNode X ty (.conv .pointerToInt e cf fe)) (ValOk ty) := by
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

theorem node_convIntPtr {cf fe : Bool} {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.conv .intToPointer e cf fe) = true) :
    Succ (rvalueNode X ty (.conv .intToPointer e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hint, hty⟩ := h
  obtain ⟨k, hk⟩ := intTy_of hint
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hk fun v hv => Succ.bind (succ_asInt' (hv ▸ isIntSty_sty k)) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_ptr hty _)

theorem node_convInt {cf fe : Bool} (hc : Compat X Y) {ty : QualType} {k e} (ih : IH X Y e) (hk : Typed.intConv k = true)
    (h : Typed.node' Y ty (.conv k e cf fe) = true) : Succ (rvalueNode X ty (.conv k e cf fe)) (ValOk ty) := by
  have key : Typed.expr Y e = true ∧ ((Typed.isIntTy e = true ∧ Typed.qIsIntTy ty = true) ∨
      (Typed.isPtr e = true ∧ Typed.qIsPtr ty = true ∧ Slice.QualType.slice? ty = Typed.tyOf e)) := by
    cases k <;> simp_all [Typed.node', Typed.intConv, and_assoc]
  obtain ⟨he, hint | ⟨hp, hpty, hty⟩⟩ := key
  · have go : Succ (do
        let v ← needVal (← rvalue X e)
        let t ← styOf X.T ty
        match v.1, t with
        | .ptr, .ptr => pure (some v)
        | _, _ => some <$> convFresh t v) (ValOk ty) := by
      obtain ⟨ke, hke⟩ := intTy_of hint.1
      obtain ⟨kt, hkt⟩ := slice_intTy hint.2
      refine Succ.bindVal (ih he) hke fun v hv => ?_
      refine Succ.bind (succ_styOf' hc.T hkt) fun t ht => ?_
      subst ht
      rw [hv]
      exact Succ.map (succ_convFresh (hv ▸ isIntSty_sty ke) (isIntSty_sty kt)) fun r hr => valOk_some fun τ hτ => by
        rw [hkt] at hτ; cases hτ; exact hr
    cases k <;> simp [Typed.intConv] at hk <;> rw [rvalueNode] <;> first | exact go | (intro h; exact nomatch h)
  · obtain ⟨τ, hτ⟩ := ptr_of hp
    have hτ' : Slice.QualType.slice? ty = some (.ptr τ) := hty.trans hτ
    have go : Succ (do
        let v ← needVal (← rvalue X e)
        let t ← styOf X.T ty
        match v.1, t with
        | .ptr, .ptr => pure (some v)
        | _, _ => some <$> convFresh t v) (ValOk ty) := by
      refine Succ.bindVal (ih he) hτ fun v hv => ?_
      refine Succ.bind (succ_styOf' hc.T hτ') fun t ht => ?_
      rw [sty_ptr] at hv ht
      subst ht
      rw [hv]
      exact Succ.pure (valOk_some fun τ'' h'' => by rw [hτ'] at h''; cases h''; exact hv)
    cases k <;> simp [Typed.intConv] at hk <;> rw [rvalueNode] <;> first | exact go | (intro h; exact nomatch h)

theorem node_unary {ty : QualType} {op k e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.unary op k e) = true) : Succ (rvalueNode X ty (.unary op k e)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, he, hi, hty⟩ := h
  obtain ⟨ke, hke⟩ := intTy_of hi
  have hk' : Typed.arithOk k (some (.int ke)) = true := by rw [← hke]; exact hk
  cases op <;> rw [rvalueNode] <;>
  · refine Succ.bindVal (ih he) hke fun v hv => ?_
    refine Succ.bind (succ_asInt hv) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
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

theorem node_builtin {nm : String} {fe : Bool} {ty : QualType} {b e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) = true) : Succ (rvalueNode X ty (.builtin b ⟨[e]⟩ nm fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨he, hb⟩ := h
  obtain ⟨k, hke⟩ := bitBuiltin_arg hb
  rw [hke] at hb
  obtain ⟨hs, hw, hr⟩ := bitBuiltinOk_spec hb
  rw [rvalueNode]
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

theorem node_overflow {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {o a b p} (iha : IH X Y a) (ihb : IH X Y b)
    (ihp : IH X Y p) (h : Typed.node' Y ty (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) = true) :
    Succ (rvalueNode X ty (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe)) (ValOk ty) := by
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
  refine Succ.bind (Q := fun vs => ∃ ea eb ep, vs = [⟨sty (.int ka), ea⟩, ⟨sty (.int kb), eb⟩, ⟨.ptr, ep⟩])
    ?_ fun vs hvs => ?_
  · show Succ (rvalueList X [a, b, p]) _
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
    ∃ e' cf fe t c l, e = .mk (.conv .pointerToPointer e' cf fe) t c l := by
  unfold Typed.memcpyPtrOk at h
  split at h
  · exact ⟨_, _, _, _, _, _, rfl⟩
  · cases h

/-- A pointer converted to `void *`, as an operand of `__builtin_memcpy`:
its lowering's value is a pointer. -/
theorem rvalue_ptrConv_out {e : Ast.Expr} {cf fe : Bool} {t c l s r s'}
    (h : (rvalue X (.mk (.conv .pointerToPointer e cf fe) t c l)).run s = .ok (r, s')) : ∃ p, r = some ⟨.ptr, p⟩ := by
  rw [rvalue, rvalueNode] at h
  obtain ⟨_, _, _, k₁⟩ := run_bind h
  obtain ⟨_, _, _, k₂⟩ := run_bind k₁
  obtain ⟨p, _, _, k₃⟩ := run_bind k₂
  exact ⟨p, (run_pure k₃).1⟩

theorem succ_memcpyPtr {a : Ast.Expr} (ih : IH X Y a) (ha : Typed.expr Y a = true)
    (hm : Typed.memcpyPtrOk a = true) : Succ (rvalue X a) (fun r => ∃ p, r = some ⟨.ptr, p⟩) := by
  obtain ⟨e, cf, fe, t, c, l, rfl⟩ := memcpyPtrOk_eq hm
  intro s hs
  obtain ⟨r, s', hr, ho, -⟩ := ih ha s hs
  exact ⟨r, s', hr, ho, rvalue_ptrConv_out hr⟩

theorem node_memcpy {nm : String} {fe : Bool} {ty : QualType} {a b k : Ast.Expr} (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.builtin .memcpy ⟨[a, b, k]⟩ nm fe) = true) :
    Succ (rvalueNode X ty (.builtin .memcpy ⟨[a, b, k]⟩ nm fe)) (ValOk ty) := by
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

/-- A builtin with three operands: an overflow-checking one. -/
theorem node_three {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {bi a b p} (iha : IH X Y a) (ihb : IH X Y b)
    (ihp : IH X Y p) (h : Typed.node' Y ty (.builtin bi ⟨[a, b, p]⟩ nm fe) = true) :
    Succ (rvalueNode X ty (.builtin bi ⟨[a, b, p]⟩ nm fe)) (ValOk ty) := by
  cases bi
  case overflow o => exact node_overflow hc iha ihb ihp h
  case memcpy => exact node_memcpy iha ihb h
  all_goals simp [Typed.node'] at h

theorem node_unreachable {nm : String} {fe : Bool} {ty : QualType} {b}
    (h : Typed.node' Y ty (.builtin b ⟨[]⟩ nm fe) = true) : Succ (rvalueNode X ty (.builtin b ⟨[]⟩ nm fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨hb, hv⟩ := h
  cases b <;> try cases hb
  all_goals rw [rvalueNode]
  all_goals first
    | exact Succ.pure (valOk_none (slice_void hv))
    | exact Succ.bind (succ_emit _ ⟨fun _ _ => rfl, rfl, rfl⟩) fun _ _ => Succ.pure (valOk_none (slice_void hv))

theorem node_logNot {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.logNot e) = true) : Succ (rvalueNode X ty (.logNot e)) (ValOk ty) := by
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
theorem node_toBool {cf fe : Bool} {ty : QualType} {e} (ih : IH X Y e)
    (h : Typed.node' Y ty (.conv .toBool e cf fe) = true) : Succ (rvalueNode X ty (.conv .toBool e cf fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalar_of hs
  rw [rvalueNode]
  refine Succ.bindVal (ih he) hτ fun v hv => ?_
  refine Succ.bind (succ_condOf (hv ▸ sty_scalar τ)) fun _ _ => ?_
  exact Succ.map (succ_setFresh _) fun r hr => valOk_some fun τ hτ => by
    rw [slice_bool hty] at hτ; cases hτ; exact hr

theorem node_cmpPtr {fe : Bool} {ty : QualType} {op a b} (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.cmp op .pointer a b fe) = true) : Succ (rvalueNode X ty (.cmp op .pointer a b fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hpa, hpb, hty⟩ := h
  obtain ⟨τa, hτa⟩ := ptr_of hpa
  obtain ⟨τb, hτb⟩ := ptr_of hpb
  rw [rvalueNode]
  refine Succ.bindVal (iha ha) hτa fun va hva => Succ.bind (succ_asTy hva) fun _ _ => ?_
  refine Succ.bindVal (ihb hb) hτb fun vb hvb => Succ.bind (succ_asTy hvb) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_int hty _)

theorem node_cmpInt {fe : Bool} {ty : QualType} {op k a b} (hk : k ≠ .pointer) (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.cmp op k a b fe) = true) : Succ (rvalueNode X ty (.cmp op k a b fe)) (ValOk ty) := by
  have key : Typed.expr Y a = true ∧ Typed.expr Y b = true ∧ Typed.isIntTy a = true ∧
      Typed.tyOf b = Typed.tyOf a ∧ Typed.qIsInt ty = true := by
    cases k <;> simp_all [Typed.node']
  obtain ⟨ha, hb, hia, hib, hty⟩ := key
  obtain ⟨ka, hka⟩ := intTy_of hia
  rw [rvalueNode]
  · refine Succ.bindVal (iha ha) hka fun va hva => ?_
    refine Succ.bindVal (ihb hb) (hib.trans hka) fun vb hvb => ?_
    refine Succ.bind (succ_asInt hva) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
    simp only at hw hs
    subst hw hs
    refine Succ.bind (succ_asTy hvb) fun _ _ => ?_
    exact Succ.map (succ_setFresh _) fun r hr => valOk_some fun τ hτ => by
      rw [slice_int hty] at hτ; cases hτ; exact hr
  · exact fun h => hk h

theorem node_ptrAdd {ty : QualType} {p i sz sub} (ihp : IH X Y p) (ihi : IH X Y i)
    (h : Typed.node' Y ty (.ptrAdd p i sz sub) = true) : Succ (rvalueNode X ty (.ptrAdd p i sz sub)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨hp, hi, hpp, hii, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hpp
  rw [rvalueNode]
  refine Succ.bindVal (ihp hp) hτ fun vp hvp => Succ.bind (succ_asTy hvp) fun _ _ => ?_
  obtain ⟨ki, hki⟩ := intTy_of hii
  refine Succ.bindVal (ihi hi) hki fun vi hvi => ?_
  exact Succ.bind (succ_ptrAddFresh (hvi ▸ isIntSty_sty ki) sz sub) fun _ _ => Succ.pure (valOk_ptr hty _)

theorem node_logAnd {ty : QualType} {a b} (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.logAnd a b) = true) : Succ (rvalueNode X ty (.logAnd a b)) (ValOk ty) := by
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

theorem node_logOr {ty : QualType} {a b} (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.logOr a b) = true) : Succ (rvalueNode X ty (.logOr a b)) (ValOk ty) := by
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

theorem node_comma {ty : QualType} {a b} (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.comma a b) = true) : Succ (rvalueNode X ty (.comma a b)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨ha, hb, ⟨hv, -⟩ | ⟨-, hty⟩⟩ := h
  · rw [rvalueNode]
    exact Succ.bind (iha ha) fun _ _ => Succ.mono (ihb hb) fun _ _ => fun τ hτ => by
      rw [slice_void hv] at hτ; cases hτ
  · rw [rvalueNode]
    exact Succ.bind (iha ha) fun _ _ => Succ.mono (ihb hb) fun _ hr => valOk_congr hty.symm hr

theorem node_cond (hc : Compat X Y) {ty : QualType} {c a b} (ihc : IH X Y c) (iha : IH X Y a) (ihb : IH X Y b)
    (h : Typed.node' Y ty (.cond c a b) = true) : Succ (rvalueNode X ty (.cond c a b)) (ValOk ty) := by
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

theorem node_addrOf {ty : QualType} {e} (ih : IHL X Y e)
    (h : Typed.node' Y ty (.addrOf e) = true) : Succ (rvalueNode X ty (.addrOf e)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOk_ptr h.2 _)

theorem node_assign (hc : Compat X Y) {ty : QualType} {l r} (ihl : IHL X Y l) (ihr : IH X Y r)
    (h : Typed.node' Y ty (.assign l r) = true) : Succ (rvalueNode X ty (.assign l r)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hs, hr, hrl, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalar_of hs
  have hτr : Slice.QualType.slice? r.ty = some τ := hrl.trans hτ
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => Succ.bind (succ_styOf' hc.T hτ) fun t ht => ?_
  subst ht
  refine Succ.bindVal (ihr hr) hτr fun v hv => Succ.bind (succ_asTy hv) fun _ _ => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  exact Succ.pure (valOk_sty (hty.trans hτ) _)

theorem node_compoundAssign {fe : Bool} (hc : Compat X Y) {ty : QualType} {op k l r ct a b} (ihl : IHL X Y l) (ihr : IH X Y r)
    (h : Typed.node' Y ty (.compoundAssign op k l r ct a b fe) = true) :
    Succ (rvalueNode X ty (.compoundAssign op k l r ct a b fe)) (ValOk ty) := by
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
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  refine Succ.bindVal (ihr hr) hkr fun vr hvr => ?_
  refine Succ.bind (succ_styOf' hc.T hkl) fun tl htl => ?_
  refine Succ.bind (succ_styOf' hc.T hkc) fun tc htc => ?_
  subst htl htc
  refine Succ.bind (succ_alignOfQ' hc.T hkl) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (succ_convFresh (isIntSty_sty kl) (isIntSty_sty kc)) fun y hy => ?_
  refine Succ.bind (succ_checkKind' hkc hk') fun _ _ => ?_
  refine Succ.bind (succ_arithExpr op hy (isIntSty_sty kc) (hvr ▸ isIntSty_sty kr)
    (fun hs => by rw [hvr, hkr' hs])) fun e he => ?_
  refine Succ.bind (succ_setFresh e) fun z hz => ?_
  refine Succ.bind (succ_convFresh (hz.trans he ▸ isIntSty_sty kc) (isIntSty_sty kl)) fun z' hz' => ?_
  exact Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_some fun τ hτ => by
    rw [hty, Typed.tyOf, hkl] at hτ; cases hτ; exact hz')

theorem node_ptrCompoundAssign (hc : Compat X Y) {ty : QualType} {l i sz sub} (ihl : IHL X Y l) (ihi : IH X Y i)
    (h : Typed.node' Y ty (.ptrCompoundAssign l i sz sub) = true) :
    Succ (rvalueNode X ty (.ptrCompoundAssign l i sz sub)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hpl, hi, hii, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hpl
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  obtain ⟨ki, hki⟩ := intTy_of hii
  refine Succ.bindVal (ihi hi) hki fun vi hvi => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (succ_ptrAddFresh (hvi ▸ isIntSty_sty ki) sz sub) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  exact Succ.pure (valOk_sty (τ := .ptr τ) (hty.trans hτ) _)

theorem node_incDec {fe : Bool} (hc : Compat X Y) {ty : QualType} {pre inc l k ct} (ihl : IHL X Y l)
    (h : Typed.node' Y ty (.incDec pre inc l k ct fe) = true) :
    Succ (rvalueNode X ty (.incDec pre inc l k ct fe)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, hl, hil, hct, hty, -⟩ := h
  obtain ⟨kl, hkl⟩ := intTy_of hil
  obtain ⟨kc, hkc⟩ := slice_intTy hct
  have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  refine Succ.bind (succ_styOf' hc.T hkl) fun tl htl => ?_
  refine Succ.bind (succ_styOf' hc.T hkc) fun tc htc => ?_
  subst htl htc
  refine Succ.bind (succ_alignOfQ' hc.T hkl) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (succ_convFresh (isIntSty_sty kl) (isIntSty_sty kc)) fun y hy => ?_
  refine Succ.bind (succ_checkKind' hkc hk') fun _ _ => ?_
  refine Succ.bind (succ_asInt hy) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
  simp only at hw hs
  subst hw hs
  refine Succ.bind (succ_setFresh _) fun z hz => ?_
  refine Succ.bind (succ_convFresh (hz ▸ isIntSty_int _ _) (isIntSty_sty kl)) fun z' hz' => ?_
  refine Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_some fun τ hτ => ?_)
  rw [hty, Typed.tyOf, hkl] at hτ; cases hτ
  cases pre
  · rfl
  · exact hz'

theorem node_ptrIncDec (hc : Compat X Y) {ty : QualType} {pre inc l sz} (ihl : IHL X Y l)
    (h : Typed.node' Y ty (.ptrIncDec pre inc l sz) = true) :
    Succ (rvalueNode X ty (.ptrIncDec pre inc l sz)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hpl, hty⟩ := h
  obtain ⟨τ, hτ⟩ := ptr_of hpl
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  refine Succ.bind (succ_alignOfQ' hc.T hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  exact Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOk_sty (τ := .ptr τ) (hty.trans hτ) _)

theorem succ_sigOf {T : Target} (hT : T = Target.x86_64_linux) {f : FunType} (h : Typed.funTypeOk f = true) :
    Succ (sigOf T f) (fun sig => (∀ τ, Slice.QualType.slice? f.ret = some τ → sig.ret = some (sty τ)) ∧
      f.params.mapM (fun q => styOf? Target.x86_64_linux q.ty) = some sig.params) := by
  subst hT
  obtain ⟨sig, hs, hr⟩ := sigOf?_ok h
  unfold sigOf; rw [hs]; exact Succ.pure ⟨hr, sigOf?_params hs⟩

theorem callee_inv {e : Ast.Expr} (h : Typed.callee Y e = true) :
    ∃ f t c l cf fe t' c' l', e = .mk (.conv .functionDecay (.mk (.var (.global f)) t c l) cf fe) t' c' l' ∧
      (C.declLinkage Y.P f).isSome = true := by
  unfold Typed.callee at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

/-- The arguments have the lowered types of the parameters `qs`. -/
def ArgsOk (qs : List QualType) (vs : List AExpr) : Prop :=
  qs.mapM (fun q => styOf? Target.x86_64_linux q.ty) = some (vs.map (·.1))

/-- The induction hypothesis for a call's arguments. -/
abbrev IHA (X : ECtx) (Y : Typed.Ctx) (args : Array Ast.Expr) : Prop :=
  ∀ qs, Typed.argList Y args.toList qs = true → Succ (rvalueArgs X args) (ArgsOk qs)

theorem node_call (hc : Compat X Y) {ty : QualType} {fn args fty gen} (iha : IHA X Y args)
    (h : Typed.node' Y ty (.call fn args fty gen) = true) : Succ (rvalueNode X ty (.call fn args fty gen)) (ValOk ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨hcal, hft, hret, -, hargs, -⟩ := h
  obtain ⟨f, t, c, l, cf, fe, t', c', l', rfl, hf⟩ := callee_inv hcal
  simp only [Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at hret
  rw [rvalueNode]
  dsimp only
  refine Succ.bind (succ_symRef hc hf) fun _ _ => ?_
  refine Succ.bind (Succ.pure (P := fun _ => True) trivial) fun _ _ => ?_
  refine Succ.bind (iha _ hargs) fun vs hvs => ?_
  refine Succ.bind (succ_sigOf hc.T hft) fun sig ⟨hsig, hps⟩ => ?_
  have hp : vs.map (·.1) = sig.params := by
    unfold ArgsOk at hvs; exact Option.some.inj (hvs.symm.trans hps)
  cases hr : sig.ret with
  | none =>
    refine Succ.bind (succ_emitI _ (by simp [Instr.sigOk, hp])) fun _ _ => Succ.pure fun τ hτ => ?_
    rw [← hret.1] at hτ
    rw [hsig τ hτ] at hr; cases hr
  | some t =>
    refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _ (by simp [Instr.sigOk, hp, hr]))
      fun _ _ => Succ.pure ?_
    refine valOk_some fun τ hτ => ?_
    rw [← hret.1] at hτ
    rw [hsig τ hτ] at hr; cases hr; rfl

theorem lvalue_var_local (hc : Compat X Y) {x t c l} (h : Typed.lvalue Y (.mk (.var (.local x)) t c l) = true) :
    Succ (lvalue X (.mk (.var (.local x)) t c l)) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.slot x h)
  rw [lvalue, lvalueNode, hs]
  exact Succ.pure trivial

theorem lvalue_var_global (hc : Compat X Y) {g t c l} (h : Typed.lvalue Y (.mk (.var (.global g)) t c l) = true) :
    Succ (lvalue X (.mk (.var (.global g)) t c l)) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  rw [lvalue, lvalueNode]
  exact Succ.bind (succ_symRef hc h) fun _ _ => Succ.pure trivial

theorem lvalue_deref {sb : Bool} {e t c l} (ih : IH X Y e) (h : Typed.lvalue Y (.mk (.deref e sb) t c l) = true) :
    Succ (lvalue X (.mk (.deref e sb) t c l)) (fun _ => True) := by
  simp only [Typed.lvalue, Bool.and_eq_true] at h
  obtain ⟨τ, hτ⟩ := ptr_of h.2
  rw [lvalue, lvalueNode]
  exact Succ.bindVal (ih h.1) hτ fun v hv => Succ.mono (succ_asTy hv) fun _ _ => trivial

theorem lvalue_member (hc : Compat X Y) {e c i t cat l} (ih : IHL X Y e)
    (h : Typed.lvalue Y (.mk (.member e c i) t cat l) = true) :
    Succ (lvalue X (.mk (.member e c i) t cat l)) (fun _ => True) := by
  simp only [Typed.lvalue, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, -⟩, hm⟩ := h
  unfold Typed.memberOk at hm
  rw [← hc.P] at hm
  rw [lvalue, lvalueNode]
  refine Succ.bind (ih he) fun _ _ => ?_
  split
  · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial
  · rename_i hn; rw [hn] at hm; cases hm

theorem list_cons {e es q qs} (ih : IH X Y e)
    (ihs : Typed.argList Y es qs = true → Succ (rvalueList X es) (ArgsOk qs))
    (h : Typed.argList Y (e :: es) (q :: qs) = true) : Succ (rvalueList X (e :: es)) (ArgsOk (q :: qs)) := by
  simp only [Typed.argList, Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨he, hq, hs, hl⟩ := h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  rw [rvalueList]
  exact Succ.bindVal (ih he) (hq.trans hτ) fun v hv => Succ.bind (ihs hl) fun vs hvs => Succ.pure (by
    unfold ArgsOk at hvs ⊢
    simp [List.mapM_cons, styOf?_slice hτ, hvs, hv])

/-! ### The induction over expressions -/

mutual
/-- **Expressions**: lowering a `Typed` expression succeeds, with a
value of its type. -/
theorem rvalue_succ (hc : Compat X Y) : ∀ e : Ast.Expr, IH X Y e
  | .mk n ty _ _, h => by
    rw [rvalue]
    exact node_succ hc ty n (by simpa [Typed.expr] using h)

theorem node_succ (hc : Compat X Y) :
    ∀ (ty : QualType) (n : ExprNode), Typed.node' Y ty n = true → Succ (rvalueNode X ty n) (ValOk ty)
  | _, .intConst _, h => node_intConst hc h
  | _, .sizeofType .., h => node_sizeofType hc h
  | _, .alignofType .., h => node_alignofType hc h
  | _, .conv .lvalue e _ _, h => node_convLvalue hc (lvalue_succ hc e) h
  | _, .conv .arrayDecay e _ _, h => node_convArray (lvalue_succ hc e) h
  | _, .conv .toVoid e _ _, h => node_convVoid (rvalue_succ hc e) h
  | _, .conv .nullToPointer e _ _, h => node_convNull (rvalue_succ hc e) h
  | _, .conv .pointerToPointer e _ _, h => node_convPtr (rvalue_succ hc e) h
  | _, .conv .pointerToInt e _ _, h => node_convPtrInt hc (rvalue_succ hc e) h
  | _, .conv .intToPointer e _ _, h => node_convIntPtr (rvalue_succ hc e) h
  | _, .conv .intPromotion e _ _, h => node_convInt hc (rvalue_succ hc e) rfl h
  | _, .conv .usualArith e _ _, h => node_convInt hc (rvalue_succ hc e) rfl h
  | _, .conv .defaultArgPromotion e _ _, h => node_convInt hc (rvalue_succ hc e) rfl h
  | _, .conv .assign e _ _, h => node_convInt hc (rvalue_succ hc e) rfl h
  | _, .conv .cast e _ _, h => node_convInt hc (rvalue_succ hc e) rfl h
  | _, .unary _ _ e, h => node_unary (rvalue_succ hc e) h
  | _, .logNot e, h => node_logNot (rvalue_succ hc e) h
  | _, .conv .toBool e _ _, h => node_toBool (rvalue_succ hc e) h
  | _, .arith _ _ a b _, h => node_arith (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ .pointer a b _, h => node_cmpPtr (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ (.signed _) a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ (.unsigned _) a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ .float a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ .double a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ .longDouble a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ .complexFloat a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cmp _ .complexDouble a b _, h => node_cmpInt nofun (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .ptrAdd p i _ _, h => node_ptrAdd (rvalue_succ hc p) (rvalue_succ hc i) h
  | _, .logAnd a b, h => node_logAnd (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .logOr a b, h => node_logOr (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .cond c a b, h => node_cond hc (rvalue_succ hc c) (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .comma a b, h => node_comma (rvalue_succ hc a) (rvalue_succ hc b) h
  | _, .addrOf e, h => node_addrOf (lvalue_succ hc e) h
  | _, .assign l r, h => node_assign hc (lvalue_succ hc l) (rvalue_succ hc r) h
  | _, .compoundAssign _ _ l r _ _ _ _, h => node_compoundAssign hc (lvalue_succ hc l) (rvalue_succ hc r) h
  | _, .ptrCompoundAssign l i _ _, h => node_ptrCompoundAssign hc (lvalue_succ hc l) (rvalue_succ hc i) h
  | _, .incDec _ _ l _ _ _, h => node_incDec hc (lvalue_succ hc l) h
  | _, .ptrIncDec _ _ l _, h => node_ptrIncDec hc (lvalue_succ hc l) h
  | _, .call _ args _ _, h => node_call hc (args_succ hc args) h
  | _, (.var _), h => by simp [Typed.node'] at h
  | _, (.floatConst _), h => by simp [Typed.node'] at h
  | _, (.stringLit _), h => by simp [Typed.node'] at h
  | _, (.ptrDiff _ _ _), h => by simp [Typed.node'] at h
  | _, (.deref _ _), h => by simp [Typed.node'] at h
  | _, (.member _ _ _), h => by simp [Typed.node'] at h
  | _, (.bitField _ _ _), h => by simp [Typed.node'] at h
  | _, .builtin _ ⟨[e]⟩ _ _, h => node_builtin (rvalue_succ hc e) h
  | _, .builtin b ⟨[]⟩ _ _, h => node_unreachable h
  | _, .builtin _ ⟨[a, b, p]⟩ _ _, h => node_three hc (rvalue_succ hc a) (rvalue_succ hc b) (rvalue_succ hc p) h
  | _, .builtin _ ⟨[_, _]⟩ _ _, h => by simp [Typed.node'] at h
  | _, .builtin _ ⟨_ :: _ :: _ :: _ :: _⟩ _ _, h => by simp [Typed.node'] at h
  | _, (.vaArg _), h => by simp [Typed.node'] at h
  | _, (.compoundLit _ _), h => by simp [Typed.node'] at h
  | _, (.stmtExpr _ _ _), h => by simp [Typed.node'] at h
  | _, (.conv .functionDecay _ _ _), h => by simp [Typed.node', Typed.intConv] at h
  | _, (.conv .toTransparentUnion _ _ _), h => by simp [Typed.node', Typed.intConv] at h
  | _, (.complexConst ..), h => by simp [Typed.node'] at h
  | _, (.vlaSizeof ..), h => by simp [Typed.node'] at h
  | _, (.vmPtrAdd ..), h => by simp [Typed.node'] at h
  | _, (.vmPtrDiff ..), h => by simp [Typed.node'] at h
  | _, (.complexPart ..), h => by simp [Typed.node'] at h
  | _, (.intPtrAddAssign ..), h => by simp [Typed.node'] at h
  | _, (.atomicLoad ..), h => by simp [Typed.node'] at h
  | _, (.atomicStore ..), h => by simp [Typed.node'] at h
  | _, (.atomicExchange ..), h => by simp [Typed.node'] at h
  | _, (.atomicRMW ..), h => by simp [Typed.node'] at h
  | _, (.atomicCompareExchange ..), h => by simp [Typed.node'] at h
  | _, (.atomicFence ..), h => by simp [Typed.node'] at h
  | _, (.atomicSignalFence ..), h => by simp [Typed.node'] at h

/-- **Designators**: lowering the address of a `Typed` designator
succeeds. -/
theorem lvalue_succ (hc : Compat X Y) : ∀ e : Ast.Expr, IHL X Y e
  | .mk (.var (.local _)) _ _ _, h => lvalue_var_local hc h
  | .mk (.var (.global _)) _ _ _, h => lvalue_var_global hc h
  | .mk (.deref e _) _ _ _, h => lvalue_deref (rvalue_succ hc e) h
  | .mk (.intConst _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.floatConst _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.stringLit _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.conv _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.unary _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.logNot _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.arith _ _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.cmp _ _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrAdd _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrDiff _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.logAnd _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.logOr _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.cond _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.comma _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.addrOf _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.member e _ _) _ _ _, h => lvalue_member hc (lvalue_succ hc e) h
  | .mk (.bitField _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.assign _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.compoundAssign _ _ _ _ _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrCompoundAssign _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.incDec _ _ _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.ptrIncDec _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.call _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.builtin _ _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.vaArg _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.compoundLit _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.stmtExpr _ _ _) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.complexConst ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.vlaSizeof ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.vmPtrAdd ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.vmPtrDiff ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.complexPart ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.intPtrAddAssign ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicLoad ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicStore ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicExchange ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicRMW ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicCompareExchange ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicFence ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.atomicSignalFence ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.sizeofType ..) _ _ _, h => by simp [Typed.lvalue] at h
  | .mk (.alignofType ..) _ _ _, h => by simp [Typed.lvalue] at h

theorem args_succ (hc : Compat X Y) : ∀ args : Array Ast.Expr, IHA X Y args
  | ⟨es⟩, qs, h => by
    rw [rvalueArgs]
    exact list_succ hc es qs h

/-- **Arguments**: lowering `Typed` arguments succeeds. -/
theorem list_succ (hc : Compat X Y) :
    ∀ (es : List Ast.Expr) (qs : List QualType), Typed.argList Y es qs = true → Succ (rvalueList X es) (ArgsOk qs)
  | [], [], _ => by rw [rvalueList]; exact Succ.pure rfl
  | [], _ :: _, h => by simp [Typed.argList] at h
  | e :: es, q :: qs, h => list_cons (rvalue_succ hc e) (list_succ hc es qs) h
  | _ :: _, [], h => by simp [Typed.argList] at h
end

end VerifiedCC.Proof.Lower
