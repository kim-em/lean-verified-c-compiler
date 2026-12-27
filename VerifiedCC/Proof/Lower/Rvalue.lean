/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Lower.SliceV
import VerifiedCC.Proof.Lower.CodeRun
import VerifiedCC.Frontend.IdentityCastFacts
import VerifiedCC.Proof.Lower.BfPins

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

variable {X : ECtx} {Y : Typed.Ctx} {fl vo am bf : Bool}

/-- The induction hypothesis for an operand, with the typing facts at the
flag `vo` (`vol`): a value of the lowered type of its type's
`sliceAt? vo` (`ValOkAt`). -/
abbrev IH (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) (fl vo : Bool) (am : Bool := false) (bf : Bool := false) : Prop :=
  Typed.expr Y e fl false vo am bf = true → Succ (rvalue X e fl) (ValOkAt Y.P.enums vo e.ty)

abbrev IHL (X : ECtx) (Y : Typed.Ctx) (e : Ast.Expr) (fl vo : Bool) (am : Bool := false) (bf : Bool := false) : Prop :=
  Typed.lvalue Y e fl false vo am bf = true → Succ (lvalue X e fl) (fun _ => True)

/-- The lowering's and the typing's unit tables agree (`Compat.P`). -/
theorem Compat.enums {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) : X.P.enums = Y.P.enums := by
  rw [hc.P]; rfl

theorem succ_styOfAt {es es' : Array EnumInfo} {T : Target} (hT : T = Target.x86_64_linux) (hE : es = es') {q : QualType} {τ : Ty} {fl : Bool}
    (h : Slice.QualType.sliceAt? es' vo q = some τ) : Succ (styOf es T q fl) (· = sty τ) := by
  subst hT hE; unfold styOf; rw [styOf?_sliceAtFl h]; exact Succ.pure rfl

theorem succ_alignOfQAt {T : Target} {es es' : Array LeanCFrontend.Ast.EnumInfo} (hT : T = Target.x86_64_linux) (hE : es = es') {q : QualType} {τ : Ty}
    (h : Slice.QualType.sliceAt? es' vo q = some τ) : Succ (alignOfQ T es q) (fun _ => True) := by
  subst hT hE; unfold alignOfQ
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (alignOf_sliceAt h)
  rw [ha]; exact Succ.pure trivial

/-- A read through an lvalue of type `q` (`loadI`, not of a
read-modify-write), volatile or not: a volatile one is a `vload` when the
lowering makes the access (`volOk`). -/
theorem succ_loadIAt {t : Sty} (x : Temp t) (a : Expr .ptr) (al : Nat) (k : LoadKind) {q : QualType}
    (hv : q.quals.volatile = true → volOk t k = true) : Succ (loadI x a al k q) (fun _ => True) := by
  unfold loadI ldInstr
  cases hq : q.quals.volatile
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact succ_emitI _
  · simp only [hv hq, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    exact succ_emitI _

/-- A store through an lvalue of type `q` (`storeI`), volatile or not: a
volatile one is a `vstore` when the lowering makes the access (`volOk`). -/
theorem succ_storeIAt {t : Sty} (T : Target) (es : Array LeanCFrontend.Ast.EnumInfo) (a : Expr .ptr) (v : Expr t) (al : Nat) {q : QualType}
    (hv : q.quals.volatile = true → volOk t (readKind T es q) = true) : Succ (storeI T es a v al q) (fun _ => True) := by
  unfold storeI stInstr
  cases hq : q.quals.volatile
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact succ_emitI _
  · simp only [hv hq, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact succ_emitI _

theorem succ_initI {t : Sty} (T : Target) (es : Array LeanCFrontend.Ast.EnumInfo) (a : Expr .ptr) (v : Expr t) (al : Nat) {q : QualType}
    (hv : q.quals.volatile = true → volOk t (readKind T es q) = true) : Succ (initI T es a v al q) (fun _ => True) := by
  unfold initI initInstr
  cases hq : q.quals.volatile
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact succ_emitI _
  · simp only [hv hq, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact succ_emitI _

theorem volOk_of {t : Sty} {k : LoadKind} (ht : ∀ f, t ≠ .flt f) (hk : k ≠ .fnPtr) (he : k ≠ .entry) :
    volOk t k = true := by
  unfold volOk; split
  · exact absurd rfl (ht _)
  · exact absurd rfl hk
  · exact absurd rfl he
  · rfl

/-- A read through an lvalue whose chunk is not a function pointer's
(`C.Chunk.fnPtr`) is not read as one (`readKind`). -/
theorem chunkOf_enum_ne_fnPtr {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {e : Nat} :
    C.chunkOf T es (.enum e) ≠ some .fnPtr := by
  simp only [C.chunkOf]
  split
  · split <;> simp
  · simp

theorem readKind_ne_fnPtr {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} (h : C.chunkOf T es q.ty ≠ some .fnPtr) :
    readKind T es q ≠ .fnPtr := by
  unfold readKind C.accessOf
  split
  · rename_i heq; split at heq
    · rename_i hc _; cases heq; exact absurd hc h
    · cases heq
  · split <;> nofun
  · nofun

/-- **The lowering makes every volatile access of a slice type at the
flag** (`volOk`): a volatile lvalue of a type of `sliceAt? vo` is an
integer or a pointer to an object, never floating (`sliceAt_ne_flt`) nor
a pointer to a function (`Slice.volOkTy`, #1370: `sliceV?` refuses a
volatile one). At `vo := false` no slice type is volatile. -/
theorem volOk_sliceAt {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} (hT : T = Target.x86_64_linux) {q : QualType} {τ : Ty}
    (h : Slice.QualType.sliceAt? es vo q = some τ) : q.quals.volatile = true → volOk (sty τ) (readKind T es q) = true := by
  subst hT
  intro hv
  cases vo
  · rw [slice_nonvol h] at hv; cases hv
  · obtain ⟨t, qs, w⟩ := q
    have hq : Slice.sliceQualsAt (Slice.volOkTy t) qs = true := by
      simp only [Slice.QualType.sliceAt?, Slice.QualType.sliceV?] at h
      split at h
      · assumption
      · cases h
    have hok : Slice.volOkTy t = true := by
      simp only [QualType.quals] at hv
      simp only [Slice.sliceQualsAt, hv, Bool.not_true, Bool.or_false, Bool.and_eq_true] at hq
      exact hq.1.1
    obtain ⟨t', qs', w', he, ⟨k, -, hk', rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h <;> cases he
    · refine volOk_of (fun f h => ?_) (readKind_ne_fnPtr ?_) (readKind_ne_entry _ _ _)
      · cases k <;> simp [sty] at h
      · rcases hk' with rfl | ⟨e, rfl, -⟩
        · cases k <;> simp [C.chunkOf, QualType.ty]
        · exact chunkOf_enum_ne_fnPtr
    · refine volOk_of (fun f h => by simp [sty] at h) (readKind_ne_fnPtr ?_) (readKind_ne_entry _ _ _)
      obtain ⟨u, uq, uw⟩ := q'
      cases u <;> simp_all [Slice.volOkTy, C.chunkOf, QualType.ty]

theorem succ_checkKindAt {es : Array EnumInfo} {T : Target} {k : ArithKind} {q : QualType} {τ : Ty}
    (hτ : Slice.QualType.sliceAt? es vo q = some τ) (hk : Typed.arithOk k (some τ) = true) :
    Succ (checkKind T k (sty τ)) (fun _ => True) := by
  have hnb := hk
  obtain ⟨ik, rfl, rfl⟩ := kindR_of_arithOk hk
  have hnb := arithOk_not_bool hnb
  obtain ⟨_, _, _, -, ⟨k', hok, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape hτ <;> cases h'
  cases ik <;> simp [Slice.intKindOk] at hok hnb <;> exact Succ.pure trivial

/-- Lower an operand of slice type `τ` (at the flag `vo`) as a value. -/
theorem Succ.bindValAt {es : Array EnumInfo} {β : Type} {x : LM (Option AExpr)} {ty : QualType} {τ : Ty} (hx : Succ x (ValOkAt es vo ty))
    (hτ : Slice.QualType.sliceAt? es vo ty = some τ) {f : AExpr → LM β} {P : β → Prop}
    (hf : ∀ v : AExpr, v.1 = sty τ → Succ (f v) P) : Succ (x >>= fun r => needVal r >>= f) P :=
  Succ.bind hx fun r hr => by
    obtain ⟨v, rfl, hv⟩ := hr τ hτ
    exact Succ.bind (succ_needVal rfl) fun _ h => h ▸ hf v hv

theorem node_intConst (hc : Compat X Y) {ty : QualType} {v : Int} (h : Typed.node' Y ty (.intConst v) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.intConst v) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := sliceAt_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOfAt hc.T hc.enums hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOkAt_sty hk _)

theorem node_sizeofType (hc : Compat X Y) {ty : QualType} {t} {v : Nat} {e} (h : Typed.node' Y ty (.sizeofType t v e) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.sizeofType t v e) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := sliceAt_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOfAt hc.T hc.enums hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOkAt_sty hk _)

theorem node_alignofType (hc : Compat X Y) {ty : QualType} {t} {v : Nat} {e} (h : Typed.node' Y ty (.alignofType t v e) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.alignofType t v e) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨k, hk⟩ := sliceAt_intTy h.1
  rw [rvalueNode]
  refine Succ.bind (succ_styOfAt hc.T hc.enums hk) fun t ht => ?_
  subst ht
  exact Succ.pure (valOkAt_sty hk _)

/-- The right operand of `op` (`Typed.rightOk`): of an integer type, the
left operand's unless `op` is a shift. -/
theorem rightOk_ty {es : Array EnumInfo} {op : ArithOp} {a b : Ast.Expr} {ka : IntKind} (ha : Slice.QualType.sliceAt? es vo a.ty = some (.int ka))
    (h : Typed.rightOk es op a b vo = true) :
    ∃ kb, Slice.QualType.sliceAt? es vo b.ty = some (.int kb) ∧ (shiftOf op = none → kb = ka) := by
  cases op
  case shl | shr =>
    obtain ⟨kb, hkb⟩ := intTyAt_of h
    exact ⟨kb, hkb, fun h' => by simp [shiftOf] at h'⟩
  all_goals
    simp only [Typed.rightOk, beq_iff_eq] at h
    exact ⟨ka, (h.trans ha : _), fun _ => rfl⟩

theorem node_arith {fe : Bool} {ty : QualType} {op k a b} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.arith op k a b fe) fl false vo am bf = true) : Succ (rvalueNode X ty (.arith op k a b fe) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, ha, hb, hia, hib, hty⟩ := h
  obtain ⟨ka, hka⟩ := intTyAt_of hia
  obtain ⟨kb, hkb, hkb'⟩ := rightOk_ty hka hib
  have hk' : Typed.arithOk k (some (.int ka)) = true := by
    rw [← hka]; exact hk
  -- With the flag, an integer left operand takes the integer arithmetic.
  cases fl <;> rw [rvalueNode] <;>
  · refine Succ.bindValAt (iha ha) hka fun ⟨ta, ea⟩ hva => ?_
    refine Succ.bindValAt (ihb hb) hkb fun vb hvb => ?_
    dsimp only at hva; subst hva; dsimp only [sty_intK]
    refine Succ.bind (succ_checkKindAt hka hk') fun _ _ => ?_
    refine Succ.bind (succ_arithExpr op rfl (isIntSty_sty ka) (hvb ▸ isIntSty_sty kb)
      (fun hs => by rw [hvb, hkb' hs]; rfl)) fun e he => ?_
    exact Succ.map (succ_setFresh e) fun r hr => valOkAt_some fun τ hτ => by
      rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty, tyOf_eq, hka] at hτ; cases hτ; exact hr.trans he

/-! ### Bit-field accesses at `bf := true` (BF-4b-iv-a)

A typed bit-field designator (`Typed.bfLvalue`) has the lowering's
access (`Lower.bfAcc`): `Typed.bfMemberOk` asks the facts `bfAcc`
checks. The four accesses then lower as the ordinary ones, the
designator's structure operand by the induction (`ihx`). -/

theorem bfLvalue_inv {e : Ast.Expr} {fl vl vo atom : Bool} (h : Typed.bfLvalue Y e fl vl vo atom = true) :
    ∃ x c i bty c₀ l₀, e = .mk (.bitField x c i) bty c₀ l₀ := by
  obtain ⟨n, ty, c, l⟩ := e
  cases n <;> simp only [Typed.bfLvalue, Bool.false_eq_true] at h
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem bitsOf_n_bf {n : Nat} {a : Bits} (h : bitsOf n = some a) : a.n = n := by
  unfold bitsOf at h; split at h <;> cases h <;> rfl

theorem styOf?_int_spec {es : Array EnumInfo} {k : IntKind} {fl : Bool} {w : Bits} {s : Bool} (hk : k ≠ .bool)
    (h : styOf? es Target.x86_64_linux (.int k) fl = some (.int w s)) :
    w.n = Target.x86_64_linux.intWidth k ∧ s = Target.x86_64_linux.isSigned k := by
  have key : ∀ {n : Nat} {sg : Bool}, (bitsOf n).map (fun w => Sty.int w sg) = some (.int w s) → w.n = n ∧ s = sg := by
    intro n sg h
    cases hb : bitsOf n with
    | none => rw [hb] at h; cases h
    | some a => rw [hb] at h; cases h; exact ⟨bitsOf_n_bf hb, rfl⟩
  cases fl <;> cases k <;> first | contradiction | exact key h | (simp [styOf?] at h)

/-- **A typed bit-field designator has the lowering's access**, at the
designator type's lowered type. -/
theorem bfAcc_of_bfLvalue (hc : Compat X Y) {x : Ast.Expr} {c i : Nat} {bty : QualType} {c₀ l₀} {fl vl vo atom : Bool}
    (h : Typed.bfLvalue Y (.mk (.bitField x c i) bty c₀ l₀) fl vl vo atom = true) {fl' : Bool} {w : Bits} {s : Bool}
    (hs : styOf? X.P.enums X.T bty.ty fl' = some (.int w s)) :
    ∃ bf sz, bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile fl' = some (bf, sz, w, s) := by
  have hYT : Y.T = Target.x86_64_linux := hc.YT.trans hc.T
  have hcs : X.P.composites = Y.P.composites := by rw [hc.P, Program.view_composites]
  simp only [Typed.bfLvalue, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hxv⟩, hbv⟩, hm⟩ := h
  unfold Typed.bfMemberOk at hm
  rw [hYT] at hm
  rw [hc.T] at hs ⊢
  unfold bfAcc
  rw [hcs, hs]
  simp only [hxv, hbv, Bool.or_self, Bool.false_eq_true, ite_false]
  split at hm
  · rename_i mb sz hmb hsz
    rw [hmb, hsz]
    split at hm
    · rename_i bf k hb hk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hty, -⟩, hnb⟩, hw0⟩, hwk⟩, hsg⟩, -⟩, hcov⟩, -⟩ := hm
      rw [hty] at hs
      obtain ⟨hwn, hss⟩ := styOf?_int_spec (fun he => absurd hnb (by subst he; decide)) hs
      simp only [hb]
      rw [if_pos ⟨hw0, hwn ▸ hwk, hss ▸ hsg, hcov⟩]
      exact ⟨_, _, rfl⟩
    · simp at hm
  · simp at hm

/-- `bfLoadI` succeeds, at the field's lowered type. -/
theorem succ_bfLoadI (a : Expr .ptr) (bf : BitFieldLayout) (sz : Nat) (w : Bits) (s : Bool) :
    Succ (bfLoadI a bf sz w s) (fun r => r.1 = .int w s) := by
  unfold bfLoadI
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure rfl

theorem succ_bfStoreI {w : Bits} {s : Bool} (a : Expr .ptr) (v : Expr (.int w s)) (bf : BitFieldLayout) (sz : Nat) :
    Succ (bfStoreI a v bf sz) (fun r => r.1 = .int w s) := by
  unfold bfStoreI
  exact Succ.bind (succ_emitI _) fun _ _ => succ_bfLoadI a bf sz w s

/-- The lowered type of a declared integer type is an integer one. -/
theorem styOf?_int_isInt {es : Array EnumInfo} {k : IntKind} {fl : Bool} {t : Sty}
    (h : styOf? es Target.x86_64_linux (.int k) fl = some t) : ∃ w s, t = .int w s := by
  cases fl <;> cases k <;> simp only [styOf?, Option.map_eq_some_iff] at h <;> first
    | (obtain ⟨a, -, rfl⟩ := h; exact ⟨_, _, rfl⟩)
    | (split at h <;> cases h; exact ⟨_, _, rfl⟩)
    | cases h

/-- A typed bit-field designator, of the slice's type `τ`, has the
lowering's access (`bfAcc`) at either flag, at `τ`'s lowered type. -/
theorem bfAcc_at (hc : Compat X Y) {x : Ast.Expr} {c' i : Nat} {bty : QualType} {c₀ l₀} {fl vl : Bool}
    (hb : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl vl vo am = true) {τ : Ty}
    (hτ : Slice.QualType.sliceAt? Y.P.enums vo bty = some τ) (fl' : Bool) :
    ∃ w s bfl sz, sty τ = .int w s ∧ bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl' = some (bfl, sz, w, s) := by
  obtain ⟨k, hk⟩ := bfLvalue_int hb
  have hk' : bty.ty = .int k := hk
  have hs : styOf? X.P.enums X.T bty.ty fl' = some (sty τ) := by rw [hc.T, hc.enums]; exact styOf?_sliceAtFl hτ
  obtain ⟨w, s, hws⟩ := styOf?_int_isInt (k := k) (fl := fl') (es := X.P.enums) (by rw [← hc.T, ← hk']; exact hs)
  rw [hws] at hs
  obtain ⟨bfl, sz, hacc⟩ := bfAcc_of_bfLvalue hc hb hs
  exact ⟨w, s, bfl, sz, hws, hacc⟩

/-- The load of a bit-field (`Red.bfLoad`): the structure's address,
then `bfload`, of the designator's lowered type. -/
theorem node_bfLoad {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {x : Ast.Expr} {c' i : Nat} {bty : QualType} {c₀ l₀}
    (ihx : Succ (lvalue X x fl) (fun _ => True)) (hb : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl false vo am = true)
    {τ : Ty} (hτ : Slice.QualType.sliceAt? Y.P.enums vo bty = some τ) (hτ' : Slice.QualType.sliceAt? Y.P.enums vo ty = some τ) :
    Succ (rvalueNode X ty (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  obtain ⟨w, s, bfl, sz, hws, hacc⟩ := bfAcc_at hc hb hτ fl
  rw [rvalueNode]
  simp only [hacc]
  exact Succ.bind ihx fun a _ => Succ.map (succ_bfLoadI a bfl sz w s) fun r hr =>
    valOkAt_some fun τ' h' => by rw [hτ'] at h'; cases h'; exact hr.trans hws.symm

theorem node_convLvalue {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {e} (ih : IHL X Y e fl vo am bf)
    (ihx : ∀ x c' i bty c₀ l₀, e = .mk (.bitField x c' i) bty c₀ l₀ → IHL X Y x fl vo am true)
    (h : Typed.node' Y ty (.conv .lvalue e cf fe rp) fl false vo am bf = true) : Succ (rvalueNode X ty (.conv .lvalue e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  cases hbd : isBfDesig e
  case true =>
    obtain ⟨n, ety, c₀, l₀⟩ := e
    cases n <;> simp only [isBfDesig, Bool.false_eq_true] at hbd
    rename_i x c' i
    cases bf
    · simp only [Typed.node', typed_lvalue_bf (e := .mk (.bitField x c' i) ety c₀ l₀) rfl, Bool.false_and,
        Bool.false_eq_true] at h
    · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        typed_lvalue_bf (e := .mk (.bitField x c' i) ety c₀ l₀) rfl, Bool.false_eq_true, false_or] at h
      obtain ⟨⟨hb, hs⟩, hty⟩ := h
      obtain ⟨τ, hτ⟩ := scalarAt_of hs
      exact node_bfLoad hc (ihx _ _ _ _ _ _ rfl (bfLvalue_lvalue hb)) hb hτ (hty.trans hτ)
  case false =>
  rw [node'_load_nb hbd] at h
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalarAt_of hs
  have hτ' : Slice.QualType.sliceAt? Y.P.enums vo ty = some τ := hty.trans hτ
  (rw [rvalueNode]; all_goals (first | exact not_bfDesig (isBfDesig_of_lvalue hl) | skip))
  refine Succ.bind (ih hl) fun _ _ => ?_
  refine Succ.bind (succ_styOfAt hc.T hc.enums hτ') fun t ht => ?_
  subst ht
  refine Succ.bind (succ_alignOfQAt hc.T hc.enums hτ) fun _ _ => ?_
  -- At `vol := true` a volatile lvalue is read by `vload` (`ldInstr`),
  -- which the lowering makes for its type (`volOk_sliceAt`).
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadIAt _ _ _ _ (q := e.ty) (fun hv => by
    rw [convKind_of_vol X _ hv]; exact volOk_sliceAt hc.T (hc.enums ▸ hτ) hv)) fun _ _ => ?_
  exact Succ.pure (valOkAt_sty hτ' _)

theorem valOk_congr {es : Array EnumInfo} {ty ty' : QualType} {r : Option AExpr}
    (h : Slice.QualType.slice? es ty' = Slice.QualType.slice? es ty) (hr : ValOk es ty r) : ValOk es ty' r :=
  fun τ hτ => hr τ (h ▸ hτ)

theorem node_convArray {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IHL X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .arrayDecay e cf fe rp) fl false vo am bf = true) : Succ (rvalueNode X ty (.conv .arrayDecay e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOkAt_ptr h.2 _)

/-- A function designator decays to its address (fn-ptr F3a), as an
array does. -/
theorem node_convFun {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IHL X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .functionDecay e cf fe rp) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .functionDecay e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1.1.1) fun _ _ => Succ.pure (valOkAt_fnPtr h.1.2 _)

theorem node_convVoid {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .toVoid e cf fe rp) fl false vo am bf = true) : Succ (rvalueNode X ty (.conv .toVoid e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  exact Succ.bind (ih h.1) fun _ _ => Succ.pure (valOkAt_none (sliceAt_void h.2))

theorem node_convNull {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .nullToPointer e cf fe rp) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .nullToPointer e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  rw [rvalueNode]
  refine Succ.bind (ih h.1.1) fun r _ => ?_
  match r with
  | some ⟨.ptr, _⟩ => exact Succ.pure (valOkAt_ptrFn h.2 _)
  | some ⟨.int _ _, _⟩ => exact Succ.pure (valOkAt_ptrFn h.2 _)
  | some ⟨.flt _, _⟩ => exact Succ.pure (valOkAt_ptrFn h.2 _)
  | none => exact Succ.pure (valOkAt_ptrFn h.2 _)

theorem node_convPtr {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .pointerToPointer e cf fe rp) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .pointerToPointer e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  replace h := h.1.1
  obtain ⟨⟨he, -⟩, h⟩ := h
  rw [rvalueNode]
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨τ, hτ⟩ := ptrAt_of h.1
    refine Succ.bindValAt (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ => Succ.pure ?_
    rcases Bool.or_eq_true_iff.1 h.2 with hty | hty
    · exact valOkAt_ptr hty _
    · exact valOkAt_voidPtr hty _
  · -- Between two pointers to functions (fn-ptr F3b-i).
    simp only [Bool.and_eq_true] at h
    obtain ⟨τ, hτ⟩ := fnPtrAt_of h.1
    exact Succ.bindValAt (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ =>
      Succ.pure (valOkAt_fnPtr h.2 _)

theorem node_convPtrInt {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .pointerToInt e cf fe rp) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .pointerToInt e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hp, hint, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptrAt_of hp
  obtain ⟨k, hk⟩ := sliceAt_intTy hint
  rw [rvalueNode]
  refine Succ.bindValAt (ih he) hτ fun v hv => Succ.bind (succ_asTy hv) fun _ _ => ?_
  refine Succ.bind (succ_styOfAt hc.T hc.enums hk) fun t ht => ?_
  subst ht
  cases k <;> exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ =>
    Succ.pure (valOkAt_sty hk _)

theorem node_convIntPtr {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .intToPointer e cf fe rp) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.conv .intToPointer e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hint, hty⟩ := h
  obtain ⟨k, hk⟩ := intTyAt_of hint
  rw [rvalueNode]
  refine Succ.bindValAt (ih he) hk fun v hv => Succ.bind (succ_asInt' (hv ▸ isIntSty_sty k)) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOkAt_ptr hty _)

theorem node_convInt {cf fe : Bool} {rp} (hc : Compat X Y) {ty : QualType} {k e} (ih : IH X Y e fl vo am bf) (hk : Typed.intConv k = true)
    (h : Typed.node' Y ty (.conv k e cf fe rp) fl false vo am bf = true) : Succ (rvalueNode X ty (.conv k e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  have key : Typed.expr Y e fl false vo am bf = true ∧ ((Typed.isIntTy Y.P.enums e vo = true ∧ Typed.qIsIntTy Y.P.enums ty vo = true) ∨
      ∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some (.ptr τ) ∧ Slice.QualType.sliceAt? Y.P.enums vo ty = some (.ptr τ)) := by
    have h' : Typed.expr Y e fl false vo am bf = true ∧ ((Typed.isIntTy Y.P.enums e vo = true ∧ Typed.qIsIntTy Y.P.enums ty vo = true ∧
        Typed.qIsBool Y.P.enums ty vo = false) ∨ (Slice.identityPtrCast Y.P.enums k e.ty ty = true ∧ Typed.isPtr Y.P.enums e vo = true ∧
        Typed.qIsPtr Y.P.enums ty vo = true)) := by
      cases k <;> simp_all [Typed.node', Typed.intConv, and_assoc]
    refine ⟨h'.1, ?_⟩
    rcases h'.2 with ⟨ha, hb, -⟩ | ⟨hid, hp, hq⟩
    · exact Or.inl ⟨ha, hb⟩
    · obtain ⟨-, -, hd, -⟩ := identityPtrCast_spec hid
      obtain ⟨σ, hσ⟩ := ptrAt_of hp
      obtain ⟨σ', hσ'⟩ := sliceAt_ptr hq
      have he := (sliceV_of_sliceAt hσ').symm.trans (hd.trans (sliceV_of_sliceAt hσ))
      cases he
      exact Or.inr ⟨σ, hσ, hσ'⟩
  -- With the flag, neither type is floating: the integer conversion, or
  -- the identity pointer cast.
  obtain ⟨he, hint | ⟨τ, hτ, hτ'⟩⟩ := key
  · obtain ⟨ke, hke⟩ := intTyAt_of hint.1
    obtain ⟨kt, hkt⟩ := sliceAt_intTy hint.2
    cases fl <;> cases k <;> simp [Typed.intConv] at hk <;> rw [rvalueNode] <;> first
      | (refine Succ.bindValAt (ih he) hke fun ⟨t, x⟩ hv => ?_
         dsimp only at hv; subst hv
         refine Succ.bind (succ_styOfAt hc.T hc.enums hkt) fun t ht => ?_
         subst ht; dsimp only [sty_intK]
         exact Succ.map (succ_convFresh (isIntSty_sty ke) (isIntSty_sty kt)) fun r hr =>
           valOkAt_some fun τ hτ => by rw [hkt] at hτ; cases hτ; exact hr)
      | (intro h; exact nomatch h)
  · cases fl <;> cases k <;> simp [Typed.intConv] at hk <;> rw [rvalueNode] <;> first
      | (refine Succ.bindValAt (ih he) hτ fun ⟨t, x⟩ hv => ?_
         dsimp only at hv; subst hv
         refine Succ.bind (succ_styOfAt hc.T hc.enums hτ') fun t ht => ?_
         subst ht; dsimp only [sty_ptr]
         exact Succ.pure (valOkAt_some fun τ'' h'' => by rw [hτ'] at h''; cases h''; rfl))
      | (intro h; exact nomatch h)

theorem node_unary {ty : QualType} {op k e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.unary op k e) fl false vo am bf = true) : Succ (rvalueNode X ty (.unary op k e) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, he, hi, hty⟩ := h
  obtain ⟨ke, hke⟩ := intTyAt_of hi
  have hk' : Typed.arithOk k (some (.int ke)) = true := by rw [← hke]; exact hk
  cases fl <;> cases op <;> rw [rvalueNode] <;>
  · refine Succ.bindValAt (ih he) hke fun ⟨t, x⟩ hv => ?_
    dsimp only at hv; subst hv; dsimp only [sty_intK]
    refine Succ.bind (succ_asInt rfl) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
    simp only at hw hs
    subst hw hs
    refine Succ.bind (succ_checkKindAt hke hk') fun _ _ => ?_
    exact Succ.map (succ_setFresh _) fun r hr => valOkAt_some fun τ hτ => by
      rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty, tyOf_eq, hke] at hτ; cases hτ; exact hr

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
theorem node_va {nm : String} {fe : Bool} {ty : QualType} {b e} (ih : IH X Y e fl vo am bf) (hb : b = .vaStart ∨ b = .vaEnd)
    (h : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.builtin b ⟨[e]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  rcases hb with rfl | rfl <;>
  · simp only [Typed.node', Bool.and_eq_true] at h
    obtain ⟨⟨he, hp⟩, hv⟩ := h
    obtain ⟨τ, hτ⟩ := ptrAt_of hp
    rw [rvalueNode]
    exact Succ.bindValAt (ih he) hτ fun v hv' => Succ.bind (succ_asTy hv') fun _ _ =>
      Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOkAt_none (sliceAt_void hv))

/-- `va_copy(d, s)` (varargs-defs PR 3): both pointers, then the
instruction; the value is void. -/
theorem node_vaCopy {nm : String} {fe : Bool} {ty : QualType} {d e} (ihd : IH X Y d fl vo am bf) (ihe : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.builtin .vaCopy ⟨[d, e]⟩ nm fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.builtin .vaCopy ⟨[d, e]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hd, hpd⟩, he⟩, hpe⟩, hv⟩ := h
  obtain ⟨τd, hτd⟩ := ptrAt_of hpd
  obtain ⟨τe, hτe⟩ := ptrAt_of hpe
  rw [rvalueNode]
  exact Succ.bindValAt (ihd hd) hτd fun _ hv' => Succ.bind (succ_asTy hv') fun _ _ =>
    Succ.bindValAt (ihe he) hτe fun _ hv'' => Succ.bind (succ_asTy hv'') fun _ _ =>
      Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOkAt_none (sliceAt_void hv))

/-- A builtin with two operands: only `va_copy`. -/
theorem node_two {nm : String} {fe : Bool} {ty : QualType} {bi d e} (ihd : IH X Y d fl vo am bf) (ihe : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.builtin bi ⟨[d, e]⟩ nm fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.builtin bi ⟨[d, e]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  cases bi
  case vaCopy => exact node_vaCopy ihd ihe h
  all_goals simp [Typed.node'] at h

/-- The slice's `va_arg` types are the lowering's. -/
theorem vaArgTyOk_of_slice {es : Array EnumInfo} {t : CType} (h : Slice.vaArgTyOk es t = true) :
    vaArgTyOk (C.vaTy es t) = true := by
  simp only [Slice.vaArgTyOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  have h1 := h.1
  cases t with
  | enum e =>
    simp only [Slice.vaArgTyMsgIn?] at h1
    cases hk : Slice.enumSliceKind? es e with
    | none => simp [hk] at h1
    | some k =>
      simp only [hk] at h1
      have hek := Slice.enumSliceKind?_enumKind hk
      have hm : Slice.vaArgTyMsg? (.int k) = none := by split at h1 <;> simp_all
      simp only [C.vaTy, hek]
      revert hm
      unfold Slice.vaArgTyMsg? vaArgTyOk
      split <;> simp_all
  | _ =>
    simp only [Slice.vaArgTyMsgIn?, C.vaTy] at h1 ⊢
    revert h1
    unfold Slice.vaArgTyMsg? vaArgTyOk
    split <;> simp_all

/-- `va_arg(ap, T)` (varargs PR 2): the pointer, a fresh temporary of
`T`'s IR type, the instruction. -/
theorem node_vaArg (hc : Compat X Y) {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.vaArg e) fl false vo am bf = true) : Succ (rvalueNode X ty (.vaArg e) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, hp⟩, hs⟩, hok⟩ := h
  obtain ⟨τ, hτ⟩ : ∃ τ, Slice.QualType.sliceAt? Y.P.enums vo ty = some τ := Option.isSome_iff_exists.mp (by cases vo <;> exact hs)
  obtain ⟨τp, hτp⟩ := ptrAt_of hp
  rw [rvalueNode]
  refine Succ.bind (succ_styOfAt hc.T hc.enums hτ) fun t ht => ?_
  subst ht
  have hok' : vaArgTyOk (C.vaTy X.P.enums ty.ty) = true := by
    have := vaArgTyOk_of_slice hok
    first | (rw [hc.enums]; exact this) | (rw [← hc.enums]; exact this)
  rw [if_pos hok']
  exact Succ.bindValAt (ih he) hτp fun v hv' => Succ.bind (succ_asTy hv') fun _ _ =>
    Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ =>
      Succ.pure (valOkAt_some fun τ' hτ' => by rw [hτ] at hτ'; cases hτ'; rfl)

theorem node_builtin {nm : String} {fe : Bool} {ty : QualType} {b e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl false vo am bf = true) : Succ (rvalueNode X ty (.builtin b ⟨[e]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  by_cases hva : b = .vaStart ∨ b = .vaEnd
  · exact node_va ih hva h
  have hT : Typed.node' Y ty (.builtin b ⟨[e]⟩ nm fe) fl false vo am bf =
      (Typed.expr Y e fl false vo am bf && Typed.bitBuiltinOk b (Typed.tyOf Y.P.enums e vo) (Slice.QualType.sliceAt? Y.P.enums vo ty)) := by
    cases bf <;> cases vo <;> cases b <;> first | exact absurd (Or.inl rfl) hva | exact absurd (Or.inr rfl) hva | rfl
  rw [hT] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨he, hb⟩ := h
  obtain ⟨k, hke⟩ := bitBuiltin_arg hb
  rw [hke] at hb
  obtain ⟨hs, hw, hr⟩ := bitBuiltinOk_spec hb
  rw [rvalueNode]
  all_goals try (rintro rfl; simp [BitOps.widthOf] at hw; done)
  refine Succ.bindValAt (ih he) hke fun v hv => ?_
  refine Succ.bind (succ_asInt hv) fun ⟨w, s, x⟩ ⟨hw', hs'⟩ => ?_
  simp only at hw' hs'
  subst hw' hs'
  have hx : BitOps.bitExpr? b x = some ⟨.int (BitOps.resTy b (kbits k)).1 (BitOps.resTy b (kbits k)).2,
      .conv (BitOps.tree b (BitOps.lowBits x))⟩ := by
    simp only [BitOps.bitExpr?, hs, hw, and_self, ite_true]
  simp only [hx]
  exact Succ.map (succ_setFresh _) fun r hr' => valOkAt_some fun τ hτ => by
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

theorem node_overflow {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {o a b p} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (ihp : IH X Y p fl vo am bf) (h : Typed.node' Y ty (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hp, hia, hib, hpp, hok, hty⟩ := h
  unfold Typed.ovfTargetOk at hok
  split at hok
  case h_2 => cases hok
  rename_i k pq hov
  simp only [beq_iff_eq] at hok
  obtain ⟨ka, hka⟩ := intTyAt_of hia
  obtain ⟨kb, hkb⟩ := intTyAt_of hib
  obtain ⟨τ, hτ⟩ := ptrAt_of hpp
  rw [rvalueNode]
  case x_2 => intro e he; simp at he
  simp only [hov]
  rw [if_neg (by rw [slice_nonvol hok]; simp)]
  refine Succ.bind (Q := fun vs => ∃ ea eb ep, vs = [⟨sty (.int ka), ea⟩, ⟨sty (.int kb), eb⟩, ⟨.ptr, ep⟩])
    ?_ fun vs hvs => ?_
  · show Succ (rvalueList X [a, b, p] fl) _
    rw [rvalueList]
    refine Succ.bindValAt (iha ha) hka fun va hva => ?_
    refine Succ.bind (Q := fun vs => ∃ eb ep, vs = [⟨sty (.int kb), eb⟩, ⟨.ptr, ep⟩]) ?_ fun vs hvs => ?_
    · rw [rvalueList]
      refine Succ.bindValAt (ihb hb) hkb fun vb hvb => ?_
      refine Succ.bind (Q := fun vs => ∃ ep, vs = [⟨.ptr, ep⟩]) ?_ fun vs hvs => ?_
      · rw [rvalueList]
        refine Succ.bindValAt (ihp hp) hτ fun vp hvp => ?_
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
  refine Succ.bind (succ_styOfAt (vo := false) hc.T hc.enums hok) fun t ht => ?_
  refine Succ.bind (succ_alignOfQAt (vo := false) hc.T hc.enums hok) fun al _ => ?_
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
  refine ⟨some ⟨.int .b8 false, .temp ⟨s.next + es.length - 1⟩⟩, s', ?_, hok', valOkAt_bool hty _⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hes, StateT.run_modify, hrun]
  rfl

theorem memcpyPtrOk_eq {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.memcpyPtrOk es e = true) :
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

theorem succ_memcpyPtr {a : Ast.Expr} (ih : IH X Y a fl vo am bf) (ha : Typed.expr Y a fl false vo am bf = true)
    (hm : Typed.memcpyPtrOk Y.P.enums a = true) : Succ (rvalue X a fl) (fun r => ∃ p, r = some ⟨.ptr, p⟩) := by
  obtain ⟨e, cf, fe, rp, t, c, l, rfl⟩ := memcpyPtrOk_eq hm
  intro s hs
  obtain ⟨r, s', hr, ho, -⟩ := ih ha s hs
  exact ⟨r, s', hr, ho, rvalue_ptrConv_out hr⟩

theorem node_memcpy {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {a b k : Ast.Expr} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.builtin .memcpy ⟨[a, b, k]⟩ nm fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.builtin .memcpy ⟨[a, b, k]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, -, hma, hmb, hlen, hty⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlen
  rw [rvalueNode]
  simp only [hc.enums, hv]
  refine Succ.bind (succ_memcpyPtr iha ha hma) fun r hr => ?_
  obtain ⟨pd, rfl⟩ := hr
  refine Succ.bind (Succ.pure (P := fun w : AExpr => w.1 = .ptr) rfl) fun w hw => ?_
  refine Succ.bind (succ_asTy hw) fun _ _ => ?_
  refine Succ.bind (succ_memcpyPtr ihb hb hmb) fun r hr => ?_
  obtain ⟨ps, rfl⟩ := hr
  refine Succ.bind (Succ.pure (P := fun w : AExpr => w.1 = .ptr) rfl) fun w hw => ?_
  refine Succ.bind (succ_asTy hw) fun _ _ => ?_
  exact Succ.bind (succ_emitI _) fun _ _ =>
    Succ.pure (valOkAt_voidPtr hty _)

/-- A builtin with three operands: an overflow-checking one or `memcpy`. -/
theorem node_three {nm : String} {fe : Bool} (hc : Compat X Y) {ty : QualType} {bi a b p} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (ihp : IH X Y p fl vo am bf) (h : Typed.node' Y ty (.builtin bi ⟨[a, b, p]⟩ nm fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.builtin bi ⟨[a, b, p]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  cases bi
  case overflow o => exact node_overflow hc iha ihb ihp h
  case memcpy => exact node_memcpy hc iha ihb h
  all_goals simp [Typed.node'] at h

theorem node_unreachable {nm : String} {fe : Bool} {ty : QualType} {b}
    (h : Typed.node' Y ty (.builtin b ⟨[]⟩ nm fe) fl false vo am bf = true) : Succ (rvalueNode X ty (.builtin b ⟨[]⟩ nm fe) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  obtain ⟨hb, hv⟩ := h
  cases b <;> try cases hb
  all_goals rw [rvalueNode]
  all_goals first
    | exact Succ.pure (valOkAt_none (sliceAt_void hv))
    | exact Succ.bind (succ_emit _ ⟨fun _ _ => rfl, rfl, rfl, rfl⟩) fun _ _ => Succ.pure (valOkAt_none (sliceAt_void hv))

theorem node_logNot {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.logNot e) fl false vo am bf = true) : Succ (rvalueNode X ty (.logNot e) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalarAt_of hs
  rw [rvalueNode]
  refine Succ.bindValAt (ih he) hτ fun v hv => ?_
  refine Succ.bind (succ_condOf (hv ▸ sty_scalar τ)) fun _ _ => ?_
  exact Succ.map (succ_setFresh _) fun r hr => valOkAt_some fun τ hτ => by
    rw [sliceAt_int hty] at hτ; cases hτ; exact hr

/-- A conversion to `_Bool`: as `!`, on the truth value of its operand
(`condOf`). -/
theorem node_toBool {cf fe : Bool} {rp} {ty : QualType} {e} (ih : IH X Y e fl vo am bf)
    (h : Typed.node' Y ty (.conv .toBool e cf fe rp) fl false vo am bf = true) : Succ (rvalueNode X ty (.conv .toBool e cf fe rp) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨he, hs, hty⟩ := h
  obtain ⟨τ, hτ⟩ := scalarAt_of hs
  rw [rvalueNode]
  refine Succ.bindValAt (ih he) hτ fun v hv => ?_
  refine Succ.bind (succ_condOf (hv ▸ sty_scalar τ)) fun _ _ => ?_
  exact Succ.map (succ_setFresh _) fun r hr => valOkAt_some fun τ hτ => by
    rw [sliceAt_bool hty] at hτ; cases hτ; exact hr

theorem node_cmpPtr {fe : Bool} {ty : QualType} {op a b} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.cmp op .pointer a b fe) fl false vo am bf = true) : Succ (rvalueNode X ty (.cmp op .pointer a b fe) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hp, hty⟩ := h
  obtain ⟨⟨τa, hτa⟩, ⟨τb, hτb⟩⟩ : (∃ τ, Slice.QualType.sliceAt? Y.P.enums vo a.ty = some (.ptr τ)) ∧
      ∃ τ, Slice.QualType.sliceAt? Y.P.enums vo b.ty = some (.ptr τ) := by
    rcases Bool.or_eq_true_iff.1 hp with hp | hp
    · have hp := Bool.and_eq_true_iff.1 hp
      exact ⟨ptrAt_of hp.1, ptrAt_of hp.2⟩
    · have hp := Bool.and_eq_true_iff.1 hp
      exact ⟨fnPtrAt_of (Bool.and_eq_true_iff.1 hp.1).2, fnPtrAt_of hp.2⟩
  rw [rvalueNode]
  refine Succ.bindValAt (iha ha) hτa fun va hva => Succ.bind (succ_asTy hva) fun _ _ => ?_
  refine Succ.bindValAt (ihb hb) hτb fun vb hvb => Succ.bind (succ_asTy hvb) fun _ _ => ?_
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOkAt_int hty _)

theorem node_cmpInt {fe : Bool} {ty : QualType} {op k a b} (hk : k ≠ .pointer) (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.cmp op k a b fe) fl false vo am bf = true) : Succ (rvalueNode X ty (.cmp op k a b fe) fl) (ValOkAt Y.P.enums vo ty) := by
  have key : Typed.expr Y a fl false vo am bf = true ∧ Typed.expr Y b fl false vo am bf = true ∧ Typed.isIntTy Y.P.enums a vo = true ∧
      Typed.tyOf Y.P.enums b vo = Typed.tyOf Y.P.enums a vo ∧ Typed.qIsInt Y.P.enums ty vo = true := by
    cases k <;> simp_all [Typed.node']
  obtain ⟨ha, hb, hia, hib, hty⟩ := key
  obtain ⟨ka, hka⟩ := intTyAt_of hia
  -- With the flag, an integer left operand takes the integer comparison.
  cases fl <;> rw [rvalueNode] <;> first
    | exact fun h => hk h
    | (refine Succ.bindValAt (iha ha) hka fun ⟨ta, ea⟩ hva => ?_
       refine Succ.bindValAt (ihb hb) ((tyOf_eq b vo).symm.trans (hib.trans ((tyOf_eq a vo).trans hka))) fun vb hvb => ?_
       dsimp only at hva; subst hva; dsimp only [sty_intK]
       refine Succ.bind (succ_asInt rfl) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
       simp only at hw hs
       subst hw hs
       refine Succ.bind (succ_asTy hvb) fun _ _ => ?_
       exact Succ.map (succ_setFresh _) fun r hr => valOkAt_some fun τ hτ => by
         rw [sliceAt_int hty] at hτ; cases hτ; exact hr)

theorem node_ptrAdd {ty : QualType} {p i sz sub} (ihp : IH X Y p fl vo am bf) (ihi : IH X Y i fl vo am bf)
    (h : Typed.node' Y ty (.ptrAdd p i sz sub) fl false vo am bf = true) : Succ (rvalueNode X ty (.ptrAdd p i sz sub) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨hp, hi, hpp, hii, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptrAt_of hpp
  rw [rvalueNode]
  refine Succ.bindValAt (ihp hp) hτ fun vp hvp => Succ.bind (succ_asTy hvp) fun _ _ => ?_
  obtain ⟨ki, hki⟩ := intTyAt_of hii
  refine Succ.bindValAt (ihi hi) hki fun vi hvi => ?_
  exact Succ.bind (succ_ptrAddFresh (hvi ▸ isIntSty_sty ki) sz sub) fun _ _ => Succ.pure (valOkAt_ptr hty _)

/-- Pointer subtraction: both pointers, one `ptrDiff`, its `Sty.offset`
result taken at `ptrdiff_t` (`long`), which is `Sty.offset`. -/
theorem node_ptrDiff (hc : Compat X Y) {ty : QualType} {a b sz} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.ptrDiff a b sz) fl false vo am bf = true) : Succ (rvalueNode X ty (.ptrDiff a b sz) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨-, ha, hb, hpa, hpb, hty, -⟩ := h
  obtain ⟨τa, hτa⟩ := ptrAt_of hpa
  obtain ⟨τb, hτb⟩ := ptrAt_of hpb
  rw [rvalueNode]
  refine Succ.bindValAt (iha ha) hτa fun va hva => Succ.bind (succ_asTy hva) fun _ _ => ?_
  refine Succ.bindValAt (ihb hb) hτb fun vb hvb => Succ.bind (succ_asTy hvb) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (succ_styOfAt hc.T hc.enums hty) fun t ht => ?_
  subst ht
  refine Succ.bind (succ_asTy rfl) fun _ _ => Succ.pure (valOkAt_some fun τ hτ => ?_)
  rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty] at hτ; cases hτ; rfl

theorem node_logAnd {ty : QualType} {a b} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.logAnd a b) fl false vo am bf = true) : Succ (rvalueNode X ty (.logAnd a b) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hsa, hsb, hty⟩ := h
  obtain ⟨τa, hτa⟩ := scalarAt_of hsa
  obtain ⟨τb, hτb⟩ := scalarAt_of hsb
  rw [rvalueNode]
  refine Succ.bindValAt (iha ha) hτa fun va hva => Succ.bind (succ_condOf (hva ▸ sty_scalar τa)) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun x _ => ?_
  refine Succ.bind (succ_sub' (P := fun _ => True)
    (Succ.bindValAt (ihb hb) hτb fun vb hvb => succ_truthInto (hvb ▸ sty_scalar τb))) fun r hr => ?_
  exact Succ.bind (succ_emit _ (by first | exact stOk_ite hr.2 stOk_instr | exact stOk_ite stOk_instr hr.2))
    fun _ _ => Succ.pure (valOkAt_int hty _)

theorem node_logOr {ty : QualType} {a b} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.logOr a b) fl false vo am bf = true) : Succ (rvalueNode X ty (.logOr a b) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
  obtain ⟨ha, hb, hsa, hsb, hty⟩ := h
  obtain ⟨τa, hτa⟩ := scalarAt_of hsa
  obtain ⟨τb, hτb⟩ := scalarAt_of hsb
  rw [rvalueNode]
  refine Succ.bindValAt (iha ha) hτa fun va hva => Succ.bind (succ_condOf (hva ▸ sty_scalar τa)) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun x _ => ?_
  refine Succ.bind (succ_sub' (P := fun _ => True)
    (Succ.bindValAt (ihb hb) hτb fun vb hvb => succ_truthInto (hvb ▸ sty_scalar τb))) fun r hr => ?_
  exact Succ.bind (succ_emit _ (by first | exact stOk_ite hr.2 stOk_instr | exact stOk_ite stOk_instr hr.2))
    fun _ _ => Succ.pure (valOkAt_int hty _)

theorem node_comma {ty : QualType} {a b} (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.comma a b) fl false vo am bf = true) : Succ (rvalueNode X ty (.comma a b) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨ha, hb, ⟨hv, -⟩ | ⟨-, hty⟩⟩ := h
  · rw [rvalueNode]
    exact Succ.bind (iha ha) fun _ _ => Succ.mono (ihb hb) fun _ _ => fun τ hτ => by
      rw [sliceAt_void hv] at hτ; cases hτ
  · rw [rvalueNode]
    exact Succ.bind (iha ha) fun _ _ => Succ.mono (ihb hb) fun _ hr => valOkAt_congr hty.symm hr

theorem node_cond (hc : Compat X Y) {ty : QualType} {c a b} (ihc : IH X Y c fl vo am bf) (iha : IH X Y a fl vo am bf) (ihb : IH X Y b fl vo am bf)
    (h : Typed.node' Y ty (.cond c a b) fl false vo am bf = true) : Succ (rvalueNode X ty (.cond c a b) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hcc, hsc, ha, hb, ⟨hv, -, -⟩ | ⟨hs, hta, htb⟩⟩ := h
  · obtain ⟨τc, hτc⟩ := scalarAt_of hsc
    have hvoid := sliceAt_void (es := Y.P.enums) (vo := vo) hv
    obtain ⟨t, qs, w⟩ := ty
    cases t <;> simp [Slice.isVoidTy] at hv
    rw [rvalueNode]
    refine Succ.bindValAt (ihc hcc) hτc fun vc hvc => Succ.bind (succ_condOf (hvc ▸ sty_scalar τc)) fun _ _ => ?_
    refine Succ.bind (succ_sub' (iha ha)) fun ra hra => Succ.bind (succ_sub' (ihb hb)) fun rb hrb => ?_
    exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure (valOkAt_none hvoid)
  · obtain ⟨τc, hτc⟩ := scalarAt_of hsc
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    rw [hτ] at hta htb
    rw [rvalueNode]
    refine Succ.bindValAt (ihc hcc) hτc fun vc hvc => Succ.bind (succ_condOf (hvc ▸ sty_scalar τc)) fun _ _ => ?_
    obtain ⟨t, qs, w, rfl, ⟨_, -, (rfl | ⟨_, rfl, -⟩), rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape hτ <;>
    · dsimp only [QualType.ty]
      refine Succ.bind (succ_styOfAt hc.T hc.enums hτ) fun t ht => ?_
      subst ht
      refine Succ.bind (succ_fresh _) fun _ _ => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindValAt (iha ha) hta fun va hva =>
        Succ.bind (succ_asTy hva) fun _ _ => succ_emitI _)) fun ra hra => ?_
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindValAt (ihb hb) htb fun vb hvb =>
        Succ.bind (succ_asTy hvb) fun _ _ => succ_emitI _)) fun rb hrb => ?_
      exact Succ.bind (succ_emit _ (stOk_ite hra.2 hrb.2)) fun _ _ => Succ.pure (valOkAt_sty hτ _)

theorem node_addrOf {ty : QualType} {e} (ih : IHL X Y e fl vo am bf)
    (h : Typed.node' Y ty (.addrOf e) fl false vo am bf = true) : Succ (rvalueNode X ty (.addrOf e) fl) (ValOkAt Y.P.enums vo ty) := by
  simp only [Typed.node', Bool.and_eq_true] at h
  replace h := h.1
  rw [rvalueNode]
  refine Succ.bind (ih h.1) fun _ _ => Succ.pure ?_
  rcases Bool.or_eq_true_iff.1 h.2 with h | h
  · exact valOkAt_ptr h _
  · -- Of a function designator (fn-ptr F3b-i).
    simp only [Bool.and_eq_true] at h
    exact valOkAt_fnPtr h.1.2 _

/-- A composite type has no slice type. -/
theorem slice_comp {es : Array EnumInfo} {q : QualType} {c : Nat} (h : q.ty = .composite c) : Slice.QualType.slice? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at h; subst h
  simp [Slice.QualType.slice?, Slice.CType.slice?]

/-- **A typed structure assignment** `lv = e` (`Typed.aggAssignOk`): both
designators are typed. -/
theorem node'_assignAgg {Y : Typed.Ctx} {fl vo bf : Bool} {ty : QualType} {lv e : Ast.Expr} {cf fe : Bool} {rp}
    {rty : QualType} {c : ValueCat} {l : SrcPos} {k : Nat}
    (h : Typed.node' Y ty (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c l)) fl false vo am bf = true)
    (hk : lv.ty.ty = .composite k) :
    Typed.lvalue Y lv fl false vo am bf = true ∧ Typed.lvalue Y e fl false vo am bf = true ∧
      Typed.aggAssignOk Y lv (.mk (.conv .lvalue e cf fe rp) rty c l) ty fl false vo am bf = true := by
  cases bf <;> simp only [Typed.node', bfLvalue_comp hk, Bool.or_false] at h <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  all_goals
    rcases h.2 with h' | h'
    · exfalso
      obtain ⟨τ, hτ⟩ := scalarAt_of h'.1.1.1
      rw [sliceAt_comp hk] at hτ; cases hτ
    · obtain ⟨_, _, _, _, _, _, _, _, hr, -, -, -, -, -, -, hel, -⟩ := aggAssignOk_spec h'
      cases hr
      exact ⟨h.1, hel, h'⟩

/-- **The scalar facts of a typed assignment of no structure or union**
`lv = rv`, at any `bf`: all but its left operand's typing, which at
`bf := true` may be a bit-field designator's (`node'_assignScalarAt`). -/
theorem node'_assignScalarAny {Y : Typed.Ctx} {fl vo bf : Bool} {ty : QualType} {lv rv : Ast.Expr}
    (h : Typed.node' Y ty (.assign lv rv) fl false vo am bf = true) (hk : ∀ k, lv.ty.ty ≠ .composite k) :
    Typed.isScalar Y.P.enums lv vo = true ∧ Typed.expr Y rv fl false vo am bf = true ∧
      Typed.tyOf Y.P.enums rv vo = Typed.tyOf Y.P.enums lv vo ∧ Slice.QualType.sliceAt? Y.P.enums vo ty = Typed.tyOf Y.P.enums lv vo := by
  cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h <;> rcases h.2 with h' | h'
  all_goals first
    | exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
    | (obtain ⟨k, -, -, -, -, -, -, -, -, hl, -⟩ := aggAssignOk_spec h'
       exact absurd hl (hk k))

/-- **A typed assignment of no structure or union** `lv = rv`, at the
flag `vol`: `Typed`'s scalar facts (`Typed.aggAssignOk` asks a
structure), with its left operand an lvalue when it is no bit-field
designator (`hnb`). -/
theorem node'_assignScalarAt {Y : Typed.Ctx} {fl vo bf : Bool} {ty : QualType} {lv rv : Ast.Expr}
    (h : Typed.node' Y ty (.assign lv rv) fl false vo am bf = true) (hk : ∀ k, lv.ty.ty ≠ .composite k)
    (hnb : bf = true → isBfDesig lv = false) :
    Typed.lvalue Y lv fl false vo am bf = true ∧ Typed.isScalar Y.P.enums lv vo = true ∧ Typed.expr Y rv fl false vo am bf = true ∧
      Typed.tyOf Y.P.enums rv vo = Typed.tyOf Y.P.enums lv vo ∧ Slice.QualType.sliceAt? Y.P.enums vo ty = Typed.tyOf Y.P.enums lv vo := by
  refine ⟨?_, node'_assignScalarAny h hk⟩
  cases bf
  rotate_left
  rw [node'_assign_nb (hnb rfl)] at h
  all_goals
    simp only [Typed.node', Bool.and_eq_true] at h
    exact h.1

/-- A lowered type is no structure or union. -/
theorem styOf?_noComp {es : Array EnumInfo} {T : Target} {t : CType} {fl : Bool} {s : Sty} (h : styOf? es T t fl = some s) :
    ∀ k, t ≠ .composite k := by
  rintro k rfl; rw [styOf?_comp] at h; cases h

/-- The size a structure the slice assigns has (`Slice.copyOk`). -/
theorem copyOk_size {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {c : Nat} (h : Slice.copyOk cs es c = true) :
    ∃ n, C.compSize cs c = some n ∧ 0 < n ∧ n ≤ Slice.maxCopySize := by
  unfold Slice.copyOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, h⟩, -⟩ := h
  split at h
  · rename_i n hn; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨n, hn, h⟩
  · cases h

theorem node_assign (hc : Compat X Y) {ty : QualType} {l r} (ihl : IHL X Y l fl vo am bf) (ihr : IH X Y r fl vo am bf)
    (ihe : ∀ e cf fe rp rty c lc, r = .mk (.conv .lvalue e cf fe rp) rty c lc → IHL X Y e fl vo am bf)
    (ihx : ∀ x c' i bty c₀ l₀, l = .mk (.bitField x c' i) bty c₀ l₀ → IHL X Y x fl vo am true)
    (h : Typed.node' Y ty (.assign l r) fl false vo am bf = true) : Succ (rvalueNode X ty (.assign l r) fl) (ValOkAt Y.P.enums vo ty) := by
  cases hbd : isBfDesig l
  case true =>
    obtain ⟨n, lty, c₀, l₀⟩ := l
    cases n <;> simp only [isBfDesig, Bool.false_eq_true] at hbd
    rename_i x c' i
    have hb : Typed.bfLvalue Y (.mk (.bitField x c' i) lty c₀ l₀) fl false vo am = true := by
      have h0 := h
      cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true,
        typed_lvalue_bf (e := .mk (.bitField x c' i) lty c₀ l₀) rfl, Bool.false_eq_true, false_or, false_and] at h0
      exact h0.1
    obtain ⟨k, hk⟩ := bfLvalue_int hb
    obtain ⟨hs, hr, hrl, hty⟩ := node'_assignScalarAny h (fun k' h' => by rw [hk] at h'; cases h')
    obtain ⟨τ, hτ⟩ := scalarAt_of hs
    obtain ⟨w, s, bfl, sz, hws, hacc⟩ := bfAcc_at hc hb hτ fl
    rw [rvalueNode.eq_def]
    dsimp only
    simp only [hk, hacc]
    refine Succ.bind (ihx _ _ _ _ _ _ rfl (bfLvalue_lvalue hb)) fun a _ => ?_
    refine Succ.bindValAt (ihr hr) (hrl.trans hτ) fun v hv => Succ.bind (succ_asTy (hv.trans hws)) fun v' _ => ?_
    exact Succ.map (succ_bfStoreI a v' bfl sz) fun r hr =>
      valOkAt_some fun τ' h' => by rw [hty.trans hτ] at h'; cases h'; exact hr.trans hws.symm
  case false =>
  rw [node'_assign_nb hbd] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hl, h | h⟩ := h
  · simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at h
    obtain ⟨hs, hr, hrl, hty⟩ := h
    obtain ⟨τ, hτ⟩ := scalarAt_of hs
    have hτr : Slice.QualType.sliceAt? Y.P.enums vo r.ty = some τ := hrl.trans hτ
    rw [rvalueNode_assign (fun _ hcomp => by rw [sliceAt_comp hcomp] at hτ; cases hτ) (isBfDesig_of_lvalue hl)]
    refine Succ.bind (ihl hl) fun _ _ => Succ.bind (succ_styOfAt hc.T hc.enums hτ) fun t ht => ?_
    subst ht
    refine Succ.bindValAt (ihr hr) hτr fun v hv => Succ.bind (succ_asTy hv) fun _ _ => ?_
    refine Succ.bind (succ_alignOfQAt hc.T hc.enums hτ) fun _ _ => Succ.bind (succ_storeIAt _ _ _ _ _ (volOk_sliceAt hc.T (hc.enums ▸ hτ))) fun _ _ => ?_
    exact Succ.pure (valOkAt_sty (hty.trans hτ) _)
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
        rw [hk, C.objSize, hc.P, Program.view_composites, hn]
        exact Succ.bind (succ_emitI _) fun _ _ => Succ.pure (valOkAt_none (sliceAt_comp hty))
      · cases h
    · cases h

/-- The right operand of a compound assignment (`Typed.rightOkC`): of an
integer type, the computation type's unless `op` is a shift. -/
theorem compound_rightTy {es : Array EnumInfo} {op : ArithOp} {r : Ast.Expr} {ct : QualType} {kc : IntKind}
    (hkc : Slice.QualType.sliceAt? es vo ct = some (.int kc)) (hir : Typed.rightOkC es op r ct vo = true) :
    ∃ kr, Slice.QualType.sliceAt? es vo r.ty = some (.int kr) ∧ (shiftOf op = none → kr = kc) := by
  cases op
  case shl | shr =>
    obtain ⟨kb, hkb⟩ := intTyAt_of hir
    exact ⟨kb, hkb, fun h' => by simp [shiftOf] at h'⟩
  all_goals
    simp only [Typed.rightOkC, beq_iff_eq] at hir
    exact ⟨kc, (hir.trans hkc : _), fun _ => rfl⟩

theorem node_compoundAssign {fe : Bool} (hc : Compat X Y) {ty : QualType} {op k l r ct a b} (ihl : IHL X Y l fl vo am bf) (ihr : IH X Y r fl vo am bf)
    (ihx : ∀ x c' i bty c₀ l₀, l = .mk (.bitField x c' i) bty c₀ l₀ → IHL X Y x fl vo am true)
    (h : Typed.node' Y ty (.compoundAssign op k l r ct a b fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.compoundAssign op k l r ct a b fe) fl) (ValOkAt Y.P.enums vo ty) := by
  cases hbd : isBfDesig l
  case true =>
    obtain ⟨n, lty, c₀, l₀⟩ := l
    cases n <;> simp only [isBfDesig, Bool.false_eq_true] at hbd
    rename_i x c' i
    cases bf
    · simp only [Typed.node', typed_lvalue_bf (e := .mk (.bitField x c' i) lty c₀ l₀) rfl, Bool.false_and,
        Bool.and_false, Bool.false_eq_true] at h
    simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq, Bool.or_eq_true,
      typed_lvalue_bf (e := .mk (.bitField x c' i) lty c₀ l₀) rfl, Bool.false_eq_true, false_or] at h
    obtain ⟨hk, hb, hil, -, hr, hir, hct, hty, -⟩ := h
    obtain ⟨kl, hkl⟩ := intTyAt_of hil
    obtain ⟨kc, hkc⟩ := sliceAt_intTy hct
    have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
    obtain ⟨kr, hkr, hkr'⟩ := compound_rightTy hkc hir
    obtain ⟨w, s, bfl, sz, hws, hacc⟩ := bfAcc_at hc hb hkl fl
    cases fl <;> (rw [rvalueNode]; simp only [hacc]) <;>
    · refine Succ.bind (ihx _ _ _ _ _ _ rfl (bfLvalue_lvalue hb)) fun a _ => ?_
      refine Succ.bindValAt (ihr hr) hkr fun vr hvr => ?_
      refine Succ.bind (succ_styOfAt hc.T hc.enums hkc) fun tc htc => ?_
      subst htc
      refine Succ.map (P := ValOkAt Y.P.enums vo ty) (Q := fun r : AExpr => r.1 = .int w s) ?_ fun r hr =>
        valOkAt_some fun τ hτ => by
          rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty, tyOf_eq, hkl] at hτ; cases hτ; exact hr.trans hws.symm
      unfold bfCompoundI
      dsimp only [sty_intK]
      refine Succ.bind (succ_bfLoadI a bfl sz w s) fun y0 hy0 => ?_
      refine Succ.bind (succ_convFresh (hy0 ▸ isIntSty_int w s) (isIntSty_sty kc)) fun y hy => ?_
      refine Succ.bind (succ_checkKindAt hkc hk') fun _ _ => ?_
      refine Succ.bind (succ_arithExpr op hy (isIntSty_sty kc) (hvr ▸ isIntSty_sty kr)
        (fun hs => by rw [hvr, hkr' hs]; rfl)) fun e he => ?_
      refine Succ.bind (succ_setFresh e) fun z hz => ?_
      refine Succ.bind (succ_convFresh (hz.trans he ▸ isIntSty_sty kc) (isIntSty_int w s)) fun z' hz' => ?_
      exact Succ.bind (succ_asTy hz') fun v _ => succ_bfStoreI a v bfl sz
  case false =>
  rw [node'_compound_nb hbd] at h
  have hvol : l.ty.quals.volatile = false := by
    have h' := h; simp only [Bool.and_eq_true] at h'; simpa using h'.2
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, hl, hil, -, hr, hir, hct, hty, -⟩ := h
  obtain ⟨kl, hkl⟩ := intTyAt_of hil
  obtain ⟨kc, hkc⟩ := sliceAt_intTy hct
  have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
  obtain ⟨kr, hkr, hkr'⟩ := compound_rightTy hkc hir
  -- With the flag, an integer computation type takes the integer arithmetic.
  cases fl <;> (rw [rvalueNode]; all_goals (first | exact not_bfDesig (isBfDesig_of_lvalue hl) | skip)) <;>
  · refine Succ.bind (ihl hl) fun _ _ => ?_
    refine Succ.bindValAt (ihr hr) hkr fun vr hvr => ?_
    refine Succ.bind (succ_styOfAt hc.T hc.enums hkl) fun tl htl => ?_
    refine Succ.bind (succ_styOfAt hc.T hc.enums hkc) fun tc htc => ?_
    subst htl htc
    refine Succ.bind (succ_alignOfQAt hc.T hc.enums hkl) fun _ _ => ?_
    refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (hvol)) fun _ _ => ?_
    dsimp only [sty_intK]
    refine Succ.bind (succ_convFresh (isIntSty_sty kl) (isIntSty_sty kc)) fun y hy => ?_
    refine Succ.bind (succ_checkKindAt hkc hk') fun _ _ => ?_
    refine Succ.bind (succ_arithExpr op hy (isIntSty_sty kc) (hvr ▸ isIntSty_sty kr)
      (fun hs => by rw [hvr, hkr' hs]; rfl)) fun e he => ?_
    refine Succ.bind (succ_setFresh e) fun z hz => ?_
    refine Succ.bind (succ_convFresh (hz.trans he ▸ isIntSty_sty kc) (isIntSty_sty kl)) fun z' hz' => ?_
    exact Succ.bind (succ_storeI _ _ _ _ (hvol)) fun _ _ => Succ.pure (valOkAt_some fun τ hτ => by
      rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty, tyOf_eq, hkl] at hτ; cases hτ; exact hz')

theorem node_ptrCompoundAssign (hc : Compat X Y) {ty : QualType} {l i sz sub} (ihl : IHL X Y l fl vo am bf) (ihi : IH X Y i fl vo am bf)
    (h : Typed.node' Y ty (.ptrCompoundAssign l i sz sub) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.ptrCompoundAssign l i sz sub) fl) (ValOkAt Y.P.enums vo ty) := by
  have hvol : l.ty.quals.volatile = false := by
    have h' := h; simp only [Typed.node', Bool.and_eq_true] at h'; simpa using h'.2
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hpl, hi, hii, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptrAt_of hpl
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  obtain ⟨ki, hki⟩ := intTyAt_of hii
  refine Succ.bindValAt (ihi hi) hki fun vi hvi => ?_
  refine Succ.bind (succ_alignOfQAt hc.T hc.enums hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (hvol)) fun _ _ => ?_
  refine Succ.bind (succ_ptrAddFresh (hvi ▸ isIntSty_sty ki) sz sub) fun _ _ => Succ.bind (succ_storeI _ _ _ _ (hvol)) fun _ _ => ?_
  exact Succ.pure (valOkAt_sty (τ := .ptr τ) (hty.trans hτ) _)

theorem node_incDec {fe : Bool} (hc : Compat X Y) {ty : QualType} {pre inc l k ct} (ihl : IHL X Y l fl vo am bf)
    (ihx : ∀ x c' i bty c₀ l₀, l = .mk (.bitField x c' i) bty c₀ l₀ → IHL X Y x fl vo am true)
    (h : Typed.node' Y ty (.incDec pre inc l k ct fe) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.incDec pre inc l k ct fe) fl) (ValOkAt Y.P.enums vo ty) := by
  cases hbd : isBfDesig l
  case true =>
    obtain ⟨n, lty, c₀, l₀⟩ := l
    cases n <;> simp only [isBfDesig, Bool.false_eq_true] at hbd
    rename_i x c' i
    cases bf
    · simp only [Typed.node', typed_lvalue_bf (e := .mk (.bitField x c' i) lty c₀ l₀) rfl, Bool.false_and,
        Bool.and_false, Bool.false_eq_true] at h
    simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq, Bool.or_eq_true,
      typed_lvalue_bf (e := .mk (.bitField x c' i) lty c₀ l₀) rfl, Bool.false_eq_true, false_or] at h
    obtain ⟨hk, hb, hil, hct, -, hty, -⟩ := h
    obtain ⟨kl, hkl⟩ := intTyAt_of hil
    obtain ⟨kc, hkc⟩ := sliceAt_intTy hct
    have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
    obtain ⟨w, s, bfl, sz, hws, hacc⟩ := bfAcc_at hc hb hkl fl
    cases fl <;> (rw [rvalueNode]; simp only [hacc]) <;>
    · refine Succ.bind (ihx _ _ _ _ _ _ rfl (bfLvalue_lvalue hb)) fun a _ => ?_
      refine Succ.bind (succ_styOfAt hc.T hc.enums hkc) fun tc htc => ?_
      subst htc
      refine Succ.map (P := ValOkAt Y.P.enums vo ty) (Q := fun r : AExpr => r.1 = .int w s) ?_ fun r hr =>
        valOkAt_some fun τ hτ => by
          rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty, tyOf_eq, hkl] at hτ; cases hτ; exact hr.trans hws.symm
      unfold bfIncDecI
      dsimp only [sty_intK]
      refine Succ.bind (succ_bfLoadI a bfl sz w s) fun y0 hy0 => ?_
      refine Succ.bind (succ_convFresh (hy0 ▸ isIntSty_int w s) (isIntSty_sty kc)) fun y hy => ?_
      refine Succ.bind (succ_checkKindAt hkc hk') fun _ _ => ?_
      refine Succ.bind (succ_asInt hy) fun ⟨w', s', ey⟩ ⟨hw, hs⟩ => ?_
      simp only at hw hs
      subst hw hs
      refine Succ.bind (succ_setFresh _) fun z hz => ?_
      refine Succ.bind (succ_convFresh (hz ▸ isIntSty_int _ _) (isIntSty_int w s)) fun z' hz' => ?_
      refine Succ.bind (succ_asTy hz') fun v _ => Succ.bind (succ_bfStoreI a v bfl sz) fun n hn => ?_
      exact Succ.pure (by cases pre <;> assumption)
  case false =>
  rw [node'_incDec_nb hbd] at h
  have hvol : l.ty.quals.volatile = false := by
    have h' := h; simp only [Bool.and_eq_true] at h'; simpa using h'.2
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hk, hl, hil, hct, -, hty, -⟩ := h
  obtain ⟨kl, hkl⟩ := intTyAt_of hil
  obtain ⟨kc, hkc⟩ := sliceAt_intTy hct
  have hk' : Typed.arithOk k (some (.int kc)) = true := by rw [← hkc]; exact hk
  -- With the flag, an integer object takes the integer arithmetic.
  cases fl <;> (rw [rvalueNode]; all_goals (first | exact not_bfDesig (isBfDesig_of_lvalue hl) | skip)) <;>
  · refine Succ.bind (ihl hl) fun _ _ => ?_
    refine Succ.bind (succ_styOfAt hc.T hc.enums hkl) fun tl htl => ?_
    refine Succ.bind (succ_styOfAt hc.T hc.enums hkc) fun tc htc => ?_
    subst htl htc
    refine Succ.bind (succ_alignOfQAt hc.T hc.enums hkl) fun _ _ => ?_
    refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (hvol)) fun _ _ => ?_
    dsimp only [sty_intK]
    refine Succ.bind (succ_convFresh (isIntSty_sty kl) (isIntSty_sty kc)) fun y hy => ?_
    refine Succ.bind (succ_checkKindAt hkc hk') fun _ _ => ?_
    refine Succ.bind (succ_asInt hy) fun ⟨w, s, x⟩ ⟨hw, hs⟩ => ?_
    simp only at hw hs
    subst hw hs
    refine Succ.bind (succ_setFresh _) fun z hz => ?_
    refine Succ.bind (succ_convFresh (hz ▸ isIntSty_int _ _) (isIntSty_sty kl)) fun z' hz' => ?_
    refine Succ.bind (succ_storeI _ _ _ _ (hvol)) fun _ _ => Succ.pure (valOkAt_some fun τ hτ => ?_)
    rw [show Slice.QualType.sliceAt? Y.P.enums vo ty = _ from hty, tyOf_eq, hkl] at hτ; cases hτ
    cases pre
    · rfl
    · exact hz'

theorem node_ptrIncDec (hc : Compat X Y) {ty : QualType} {pre inc l sz} (ihl : IHL X Y l fl vo am bf)
    (h : Typed.node' Y ty (.ptrIncDec pre inc l sz) fl false vo am bf = true) :
    Succ (rvalueNode X ty (.ptrIncDec pre inc l sz) fl) (ValOkAt Y.P.enums vo ty) := by
  have hvol : l.ty.quals.volatile = false := by
    have h' := h; simp only [Typed.node', Bool.and_eq_true] at h'; simpa using h'.2
  simp only [Typed.node', Bool.and_eq_true, and_assoc, beq_iff_eq] at h
  obtain ⟨hl, hpl, hty, -⟩ := h
  obtain ⟨τ, hτ⟩ := ptrAt_of hpl
  rw [rvalueNode]
  refine Succ.bind (ihl hl) fun _ _ => ?_
  refine Succ.bind (succ_alignOfQAt hc.T hc.enums hτ) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_loadI _ _ _ _ (hvol)) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  exact Succ.bind (succ_storeI _ _ _ _ (hvol)) fun _ _ => Succ.pure (valOkAt_sty (τ := .ptr τ) (hty.trans hτ) _)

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
    (h : Typed.expr Y (.mk (.conv .functionDecay (.mk (.var (.global f)) t c l) cf fe rp) t' c' l') fl false vo am bf = true) :
    (C.declLinkage Y.P f).isSome = true := by
  cases fl
  · simp only [Typed.expr, Typed.node', Typed.lvalue, Bool.and_eq_true] at h; exact h.1.1.1
  · simp only [Typed.expr] at h
    split at h
    · simp +decide [Typed.nodeF, Slice.fltConvOk] at h
    · simp only [Typed.node', Typed.lvalue, Bool.and_eq_true] at h; exact h.1.1.1

theorem lvalue_var_local (hc : Compat X Y) {x t c l} (h : Typed.lvalue Y (.mk (.var (.local x)) t c l) fl false vo am bf = true) :
    Succ (lvalue X (.mk (.var (.local x)) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.slot x h)
  rw [lvalue, lvalueNode, hs]
  exact Succ.pure trivial

theorem lvalue_var_global (hc : Compat X Y) {g t c l} (h : Typed.lvalue Y (.mk (.var (.global g)) t c l) fl false vo am bf = true) :
    Succ (lvalue X (.mk (.var (.global g)) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  rw [lvalue, lvalueNode]
  exact Succ.bind (succ_symRef hc h) fun _ _ => Succ.pure trivial

theorem lvalue_str (hc : Compat X Y) {s t c l} (h : Typed.lvalue Y (.mk (.stringLit s) t c l) fl false vo am bf = true) :
    Succ (lvalue X (.mk (.stringLit s) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue] at h
  rw [lvalue, lvalueNode, hc.P, Program.view_linkage, Program.view_strings, if_pos h]
  exact Succ.pure trivial

theorem lvalue_deref {sb : Bool} {e t c l} (ih : IH X Y e fl vo am bf) (h : Typed.lvalue Y (.mk (.deref e sb) t c l) fl false vo am bf = true) :
    Succ (lvalue X (.mk (.deref e sb) t c l) fl) (fun _ => True) := by
  simp only [Typed.lvalue, Bool.and_eq_true] at h
  obtain ⟨τ, hτ⟩ := ptrOrFnAt_of h.2
  rw [lvalue, lvalueNode]
  exact Succ.bindValAt (ih h.1) hτ fun v hv => Succ.mono (succ_asTy hv) fun _ _ => trivial

theorem lvalue_member (hc : Compat X Y) {e c i t cat l} (ih : IHL X Y e fl vo am bf)
    (h : Typed.lvalue Y (.mk (.member e c i) t cat l) fl false vo am bf = true) :
    Succ (lvalue X (.mk (.member e c i) t cat l) fl) (fun _ => True) := by
  simp only [Typed.lvalue, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, -⟩, hm⟩ := h
  unfold Typed.memberOk at hm
  rw [← Program.view_composites, ← hc.P] at hm
  rw [lvalue, lvalueNode]
  refine Succ.bind (ih he) fun _ _ => ?_
  split
  · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial
  · rename_i hn; rw [hn] at hm; cases hm

end VerifiedCC.Proof.Lower
