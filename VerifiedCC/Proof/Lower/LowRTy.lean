/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rvalue
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.Proof.Lower.BfPins
import VerifiedCC.Proof.Lower.BfSim
import VerifiedCC.Proof.Lower.BitOps
import VerifiedCC.Proof.Lower.VolTyped
import VerifiedCC.Proof.Lower.VlaTyped
import VerifiedCC.Proof.Lower.SliceV
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.AtomTyped
import VerifiedCC.Proof.Lower.VlaViews

/-!
# The result type of a lowered expression

`lowR_valOkAt`: a lowered expression (`LowR`) with the typing facts of
`Typed` has a result of the lowered type of its slice type (`ValOk`:
`styOf?` of the expression's type), by induction over `LowR` (on the
expression: only `-`/`~`, arithmetic and the comma pass on an operand's
result). `sigOf?_retAt`: a function type's lowered result type is that of
its slice result type at the flag `vol`.

With the flag (`LowRAt X true`, `Typed.expr Y e true`), `lowR_valOkTAt`
adds `FltOk`: an expression of a floating type (`Slice.QualType.flt?`)
has a result of its lowered floating type. Its proof follows `expr`'s
choice between `nodeF` and `node'` (`fltNode`). Where the typing and
the lowered operator disagree about an operand's type, there are two
arguments. For `-` and `+ - * /`, the operand's `ValOk` or `FltOk` is
contradicted: a floating operand lowered as integer arithmetic, or an
integer one lowered as `fneg` or `farith`. For `++`/`--` and compound
assignment, the `styOf?` premise of the constructor is contradicted
directly: the object type (`incDec`, `fincDec`) or the computation type
(`compound`, `fcompound`) that the typing gives is floating where the
lowering's is an integer type, or the reverse. Conversions (`itof` of
`(double)1`) and a compound assignment with an integer object and a
floating computation type (`i *= 2.5`) are not such cases: their
lowering takes the types of the typing. `sigOfT_ret` is `sigOf?_retAt`
with the floats flag.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- A result of the lowering's scalar type of `ty`. -/
theorem valOk_styOf {es : Array EnumInfo} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty = some t) (x : Expr t) :
    ValOk es ty (some ⟨t, x⟩) :=
  valOk_some fun τ hτ => by rw [styOf?_slice hτ] at h; cases h; rfl

theorem slice_voidTy {es : Array EnumInfo} {q : QualType} (h : q.ty = .void) : Slice.QualType.slice? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h
  simp [Slice.QualType.slice?, Slice.CType.slice?]

/-- The lowered result type of a function type, from its slice result
type at the flag `vol`. -/
theorem sigOf?_retAt {es : Array EnumInfo} {vo : Bool} {f : FunType} {sig : Sig} {τ : Ty} (h : sigOf? es Target.x86_64_linux f = some sig)
    (hτ : Slice.QualType.sliceAt? es vo f.ret = some τ) : sig.ret = some (sty τ) := by
  have hs := styOf?_sliceAt hτ
  obtain ⟨t, qs, w, hq, hsh⟩ := sliceAt_shape hτ
  have hv : f.ret.ty ≠ .void := by
    rw [hq]; rcases hsh with ⟨_, -, (rfl | ⟨_, rfl, -⟩), -⟩ | ⟨_, _, rfl, -⟩ <;> simp [QualType.ty]
  rw [sigOf?_ret_of h hv, hs]

theorem valOk_int_of {es : Array EnumInfo} {e : Ast.Expr} {w s} {v : Expr (.int w s)} (hi : Typed.isInt es e = true)
    (h : ValOk es e.ty (some ⟨.int w s, v⟩)) : w = .b32 ∧ s = true := by
  obtain ⟨_, hv, ht⟩ := h _ (int_of hi)
  cases hv; cases ht; exact ⟨rfl, rfl⟩

/-- `ValOk` is about the type of the result only. -/
theorem valOk_retag {es : Array EnumInfo} {ty : QualType} {t : Sty} {x y : Expr t} (h : ValOk es ty (some ⟨t, x⟩)) :
    ValOk es ty (some ⟨t, y⟩) :=
  valOk_some fun τ hτ => by obtain ⟨_, hv, ht⟩ := h τ hτ; cases hv; exact ht

theorem flt?_ty {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) : q.ty = .float k := by
  obtain ⟨t, qs, w⟩ := q
  unfold Slice.QualType.flt? at h
  split at h <;> (try split at h) <;> simp_all [QualType.ty]

theorem flt?_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    Slice.QualType.sliceAt? es vo q = none := by
  cases hs : Slice.QualType.sliceAt? es vo q with
  | none => rfl
  | some τ =>
    have hk := flt?_ty h
    obtain ⟨t, qs, w, rfl, ⟨_, -, (rfl | ⟨_, rfl, -⟩), -⟩ | ⟨_, _, rfl, -⟩⟩ := sliceAt_shape hs <;> cases hk

/-- A type returned in memory is a structure or union. -/
theorem retInMem_comp' {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType}
    (h : C.retInMem T cs es t = true) : ∃ k, t = .composite k := by
  cases t <;> simp [C.retInMem] at h ⊢

theorem flt?_comp {q : QualType} {k : Nat} (h : q.ty = .composite k) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q; simp only [QualType.ty] at h; subst h; rfl

/-- **The result type of a lowered expression** of `Typed` at the flag
`vol` is the lowered type of its slice type at the flag (`ValOkAt`); a
volatile access's (`vload`, `vassign`, ...) as its ordinary twin's. -/
theorem lowR_valOkAt {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) {va vo am bf : Bool} :
    ∀ (e : Ast.Expr) {n code r n'}, LowR X e n code r n' → Typed.expr Y e false va vo am bf = true → ValOkAt Y.P.enums vo e.ty r
  | .mk node ty c l, n, code, r, n', h, ht => by
    have ht0 := ht
    simp only [Typed.expr] at ht
    change ValOkAt Y.P.enums vo ty r
    cases h with
    -- The atomic nodes (A5-4): the object's slice type (`valOkAt_atom`).
    | aload _ hA _ | axchg _ hA _ | armwOld hA _ _ _ _ _ _ _ | armwNew hA _ _ _ _ _ _ _ _ =>
      cases am
      · atom_untyped ht
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact valOkAt_atom (hE ▸ hT ▸ hA) ht.2 _
    | astore _ hA _ _ =>
      cases am
      · atom_untyped ht
      · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        unfold storeRes; split
        · rename_i hv; exact valOkAt_none (sliceAt_voidTy hv)
        · rcases ht.2 with hv | hv
          · exact valOkAt_none' (sliceAt_void hv)
          · exact valOkAt_atom (hE ▸ hT ▸ hA) hv _
    | afence | asfence =>
      cases am
      · atom_untyped ht
      · simp only [Typed.node'] at ht; exact valOkAt_none (sliceAt_void ht)
    -- The bit-field accesses (BF-4b): of the field's declared type, as
    -- their ordinary twins'.
    | bfload _ hacc =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      cases bf
      · bf_untyped ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
          exact valOkAt_congr ht.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
        · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
          exact valOkAt_vm_congr ht.2 ht.1.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | bfassign _ hacc _ =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      cases bf
      · bf_untyped ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · exact valOkAt_congr ht.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            simp only [Ast.Expr.ty] at hk; rw [hk, styOf?_comp] at hs; cases hs
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · exact valOkAt_vm_congr ht.2 ht.1.1.1 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            simp only [Ast.Expr.ty] at hk; rw [hk, styOf?_comp] at hs; cases hs
    | bfcompound _ hacc _ _ _ _ =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      cases bf
      · bf_untyped ht
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        exact valOkAt_congr ht.1.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | bfincDec _ hacc _ _ =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      cases bf
      · bf_untyped ht
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        have hc := ht.2.1
        split <;> exact valOkAt_congr hc (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | @vlaSizeof _ _ sz _ _ _ _ _ _ _ hs =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.node', Bool.and_eq_true] at ht
        exact valOkAt_congr (by rw [sliceAt_of_slice (qIsSizeT_slice ht.2),
          sliceAt_of_slice (qIsSizeT_slice ht.1.2)]) (lowR_valOkAt hT hE sz hs ht.1.1)
    | @vlaBoundExpr _ _ _ rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        have hv := lowR_valOkAt hT hE rest hr ht.1.2
        rcases ht.2 with ((hv' | hv') | hv') | hv'
        · exact valOkAt_none' (sliceAt_void hv'.1)
        · exact valOkAt_vm_congr hv'.2 (hv'.2 ▸ hv'.1) hv
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hv'.1
          exact valOkAt_none' (flt?_sliceAt hk)
        · exact valOkAt_none' (sliceAt_compObject hv'.1)
    | vmPtrAdd _ _ _ =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact valOkAt_vptrOf ht.1.1.1.2 ht.2 _
    | vmPtrDiff _ _ _ hs =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | vmPtrCompound _ _ _ _ _ =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact valOkAt_vptrOf ht.1.1.1.1.1.2 ht.2 _
    | vmPtrIncDec _ _ _ _ =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact valOkAt_vptrOf ht.1.1.1.2 ht.2 _
    | vload _ hs _ _ _ => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | @vassign _ lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ _ _ =>
      cases va
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht.2 with ht | ha
        · exact valOkAt_congr ht.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
        · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
          rw [hk, styOf?_comp] at hs; cases hs
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht.2 with ht | ha
        · exact valOkAt_vm_congr ht.2 ht.1.1.1 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
        · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
          rw [hk, styOf?_comp] at hs; cases hs
    | vcompound _ _ hs _ _ _ _ _ =>
      have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      exact valOkAt_congr ht.1.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | vptrCompound _ _ _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.1.1.1.2
      exact valOkAt_ptrTy ⟨τ, ht.1.2.trans hτ⟩ _
    | @vincDec _ pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ _ _ =>
      have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      have hc := ht.2.1
      cases pre <;> exact valOkAt_congr hc (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | vptrIncDec _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.2
      exact valOkAt_ptrTy ⟨τ, ht.2.trans hτ⟩ _
    | intConst hs => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | sizeofType hs => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | alignofType hs => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | load _ hs _ => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | arrayDecay _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptr ht.2 _
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_vptr ht.2 _
    | funDecay _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_fnPtr ht.1.2 _
      · simp [Typed.node', Typed.intConv] at ht
    | toVoid _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_none (sliceAt_void ht.2)
    | nullPtr _ _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptrFn ht.2 _
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_vptr ht.2 _
    | nullKeep _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptrFn ht.2 _
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_vptr ht.2 _
    | ptrPtr _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht
        rcases ptrConvTy_of ht.1.1.2 with h' | h' | h'
        · exact valOkAt_ptr h' _
        · exact valOkAt_voidPtr h' _
        · exact valOkAt_fnPtr h' _
      · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at ht
        rcases ht.2 with h' | h'
        · exact valOkAt_vptr h' _
        · exact valOkAt_voidPtr h'.1 _
    | memcpyLen hv => exact valOkAt_sty (τ := .int .ulong) (sliceAt_of_slice (hE ▸ (memcpyLen_spec hv).1)) _
    | memcpy _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      exact valOkAt_voidPtr ht.2 _
    | ptrToInt _ hs => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | vaArg hs _ _ => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | intToPtr _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptr ht.2 _
    | convInt _ _ hs => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | convPtr hk _ hs =>
      exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | @unary _ op k e _ _ _ _ _ w s v _ he _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      exact valOkAt_retag (valOkAt_congr ht.2 (lowR_valOkAt hT hE e he ht.1.1.2))
    | @builtin _ b e _ _ _ _ _ w s v _ r _ _ he hr =>
      have hnv : b ≠ .vaStart ∧ b ≠ .vaEnd := by
        constructor <;> rintro rfl <;> simp [Compile.BitOps.bitExpr?, Compile.BitOps.widthOf] at hr
      rw [node'_bit hnv] at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨k, hk⟩ := bitBuiltin_arg ht.2
      have hv := lowR_valOkAt hT hE e he ht.1
      have hb := ht.2
      rw [hk] at hb
      obtain ⟨-, -, hres⟩ := bitBuiltinOk_spec hb
      obtain ⟨h1, -, -⟩ := BitOps.bitExpr?_ty hr
      obtain ⟨_, hv', hs⟩ := hv _ hk
      cases hv'
      simp only [sty, Sty.int.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact valOkAt_some fun τ hτ => by rw [h1, hres τ hτ]
    | vaStart _ | vaEnd _ | vaCopy _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      exact valOkAt_none (sliceAt_void ht.2)
    | unreachable =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      obtain ⟨hb, hv⟩ := ht
      exact valOkAt_none (sliceAt_void hv)
    | trap =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      obtain ⟨hb, hv⟩ := ht
      exact valOkAt_none (sliceAt_void hv)
    | overflow =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_bool ht.2 _
    | logNot _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_int ht.2 _
    | toBool _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_bool ht.2 _
    | @arith _ op k a b _ _ _ _ _ va _ _ _ _ _ _ ha _ _ har =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      cases har <;>
      · exact valOkAt_retag (valOkAt_congr ht.2 (lowR_valOkAt hT hE a ha ht.1.1.1.1.2))
    | cmpPtr _ _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_int ht.2 _
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_int ht.2 _
    | @cmpInt _ _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk _ _ =>
      cases k with
      | pointer => exact absurd rfl hk
      | _ => cases va <;> (simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_int ht.2 _)
    | ptrAdd _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptr ht.1.2 _
    | ptrDiff _ _ hs => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | logAnd _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_int ht.2 _
    | logOr _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_int ht.2 _
    | condVoid hv _ _ _ _ => exact valOkAt_none (sliceAt_voidTy hv)
    | condVal _ _ _ hs _ _ => exact valOkAt_styOf (hE ▸ hT ▸ hs) _
    | @comma _ a b _ _ _ _ _ _ _ _ _ _ _ hb =>
      simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with hv | ⟨_, hs⟩
      · exact fun τ hτ => by rw [sliceAt_void hv.1] at hτ; cases hτ
      · exact valOkAt_congr hs.symm (lowR_valOkAt hT hE b hb ht.1.2)
    | addrOf _ =>
      cases va
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptrFn (addrOf_ty ht.1.2) _
      · simp only [Typed.node', Bool.and_eq_true] at ht; exact valOkAt_ptr ht.1.2 _
    | @assign _ lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
      cases va
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht.2 with ht | ha
        · exact valOkAt_congr ht.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
        · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
          rw [hk, styOf?_comp] at hs; cases hs
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht.2 with ht | ha
        · exact valOkAt_vm_congr ht.2 ht.1.1.1 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
        · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
          rw [hk, styOf?_comp] at hs; cases hs
    | assignAgg _ hk hlv _ _ =>
      cases va
      · have hnb := LowLAt.not_bf hlv; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true] at ht
        obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec (ht.2.resolve_left fun h => by
          obtain ⟨τ, hτ⟩ := scalarAt_of h.1.1.1
          rw [sliceAt_comp hk] at hτ; cases hτ)
        exact valOkAt_none (sliceAt_comp hty)
      · have hnb := LowLAt.not_bf hlv; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true] at ht
        obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec (ht.2.resolve_left fun h => by
          have h1 := h.1.1.1; simp [Typed.vtyOf, vmSlice_comp hk] at h1)
        exact valOkAt_none (sliceAt_comp hty)
    | compound _ _ hs =>
      have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      exact valOkAt_congr ht.1.2 (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | ptrCompound _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.1.1.1.2
      exact valOkAt_sty (ht.1.2.trans hτ) _
    | incDec _ hs =>
      rename_i pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      have hc := ht.2.1
      cases pre <;> exact valOkAt_congr hc (valOkAt_styOf (hE ▸ hT ▸ hs) _)
    | ptrIncDec _ _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.2
      exact valOkAt_sty (ht.2.trans hτ) _
    | callVoid _ _ hsig hr =>
      cases va
      · simp only [Typed.node', Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
        intro τ hτ
        rw [sigOf?_retAt (hE ▸ hT ▸ hsig) (by rw [Frontend.Slice.callType_ret]; exact ht.1.1.1.2.1.trans hτ)] at hr; cases hr
      · simp only [Typed.node', Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
        intro τ hτ
        rw [sigOf?_retAt (hE ▸ hT ▸ hsig) (by rw [Frontend.Slice.callType_ret]; exact ht.1.1.1.2.1.trans hτ)] at hr; cases hr
    | callVal _ _ hsig hr =>
      cases va
      · simp only [Typed.node', Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
        intro τ hτ
        rw [sigOf?_retAt (hE ▸ hT ▸ hsig) (by rw [Frontend.Slice.callType_ret]; exact ht.1.1.1.2.1.trans hτ)] at hr; cases hr
        exact ⟨_, rfl, rfl⟩


      · simp only [Typed.node', Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
        intro τ hτ
        rw [sigOf?_retAt (hE ▸ hT ▸ hsig) (by rw [Frontend.Slice.callType_ret]; exact ht.1.1.1.2.1.trans hτ)] at hr; cases hr
        exact ⟨_, rfl, rfl⟩

/-! ### With the flag

With `floats`, the floats slice's expressions have the floating types
(`Slice.QualType.flt?`), which are not slice types, so `ValOk` says
nothing of them. `FltOk` says what it does for those: a value of the
lowered type (`styOf?` with the flag). -/

/-- The value of a lowered expression of floating type `ty`: a value of
its lowered type. -/
def FltOk (es : Array EnumInfo) (ty : QualType) (r : Option AExpr) : Prop :=
  ∀ k, Slice.QualType.flt? ty = some k → ∃ v, r = some v ∧ styOf? es Target.x86_64_linux ty.ty true = some v.1

theorem flt?_slice {es : Array EnumInfo} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    Slice.QualType.slice? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  have ht := flt?_ty h
  simp only [QualType.ty] at ht; subst ht
  simp [Slice.QualType.slice?, Slice.CType.slice?]

theorem slice_flt? {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) : Slice.QualType.flt? q = none := by
  cases hk : Slice.QualType.flt? q with
  | none => rfl
  | some k => rw [flt?_slice hk] at h; cases h

theorem void_flt? {q : QualType} (h : q.ty = .void) : Slice.QualType.flt? q = none := by
  cases hk : Slice.QualType.flt? q with
  | none => rfl
  | some k => rw [flt?_ty hk] at h; cases h

theorem styOf_float {es : Array EnumInfo} {T : Target} {k : FloatKind} {t : Sty} (h : styOf? es T (.float k) true = some t) :
    ∃ f, t = .flt f := by
  simp only [styOf?, Option.map_eq_some_iff] at h
  obtain ⟨f, -, rfl⟩ := h
  exact ⟨f, rfl⟩

theorem sty_ne_flt (τ : Ty) (f : C.FFmt) : sty τ ≠ .flt f := by
  cases τ <;> simp [sty]

theorem fltOk_none {es : Array EnumInfo} {ty : QualType} {r : Option AExpr} (h : Slice.QualType.flt? ty = none) : FltOk es ty r :=
  fun k hk => by rw [h] at hk; cases hk

theorem fltOk_styOf {es : Array EnumInfo} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty true = some t) (x : Expr t) :
    FltOk es ty (some ⟨t, x⟩) :=
  fun _ _ => ⟨_, rfl, h⟩

theorem fltOk_congr {es : Array EnumInfo} {ty ty' : QualType} {r : Option AExpr}
    (h : Slice.QualType.flt? ty' = Slice.QualType.flt? ty) (hr : FltOk es ty r) : FltOk es ty' r :=
  fun k hk => by
    have hk' := h.symm.trans hk
    obtain ⟨v, hv, hs⟩ := hr k hk'
    exact ⟨v, hv, by rw [flt?_ty hk, ← flt?_ty hk']; exact hs⟩

/-- A value of a type that is not floating is of no floating type. -/
theorem fltOk_notFlt {es : Array EnumInfo} {ty : QualType} {t : Sty} {x : Expr t} (h : FltOk es ty (some ⟨t, x⟩))
    (ht : ∀ f, t ≠ .flt f) : Slice.QualType.flt? ty = none := by
  cases hk : Slice.QualType.flt? ty with
  | none => rfl
  | some k =>
    obtain ⟨v, hv, hs⟩ := h k hk
    cases hv
    rw [flt?_ty hk] at hs
    obtain ⟨f, rfl⟩ := styOf_float hs
    exact absurd rfl (ht f)

/-- A floating value is of no slice type. -/
theorem valOk_flt {es : Array EnumInfo} {ty : QualType} {f : C.FFmt} {x : Expr (.flt f)} (h : ValOk es ty (some ⟨.flt f, x⟩)) :
    Slice.QualType.slice? es ty = none := by
  cases hτ : Slice.QualType.slice? es ty with
  | none => rfl
  | some τ =>
    obtain ⟨v, hv, ht⟩ := h τ hτ
    cases hv
    exact absurd ht.symm (sty_ne_flt τ f)

/-- A result of the lowering's scalar type of `ty`, with the flag. -/
theorem valOk_styOfT {es : Array EnumInfo} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty true = some t) (x : Expr t) :
    ValOk es ty (some ⟨t, x⟩) :=
  valOk_some fun τ hτ => by rw [styOf?_sliceFl hτ] at h; cases h; rfl

/-- The lowered result type of a function type, with the flag: that of
its result type, or none for `void`. -/
theorem sigOfT_ret {es : Array EnumInfo} {f : FunType} {sig : Sig} (h : sigOf? es Target.x86_64_linux f true = some sig) :
    (∀ t, sig.ret = some t → styOf? es Target.x86_64_linux f.ret.ty true = some t) ∧
      (sig.ret = none → f.ret.ty = .void) := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es Target.x86_64_linux q.ty true) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    revert h
    generalize f.ret.ty = t
    intro h
    split at h
    · cases h; exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
    · cases hs : sigStyOf? es Target.x86_64_linux t true with
      | none => rw [hs] at h; cases h
      | some t' =>
        rw [hs] at h; cases h
        exact ⟨fun _ h => (by cases h; exact (sigStyOf?_some hs)), fun h => (by cases h)⟩

/-- `==` of floating types is their equality (`FloatKind`'s `BEq` is
derived beside its `DecidableEq`). -/
theorem fltKind_beq {a b : Option FloatKind} : (a == b) = true ↔ a = b := by
  rcases a with _ | x <;> rcases b with _ | y <;> (try cases x) <;> (try cases y) <;> decide

/-- `fltKind_beq` on lists. -/
theorem fltList_beq : ∀ {a b : List (Option FloatKind)}, (a == b) = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have h' : ((x == y) && (xs == ys)) = true := h
    rw [Bool.and_eq_true] at h'
    rw [fltKind_beq.mp h'.1, fltList_beq h'.2]

theorem isSome_flt? {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) : Slice.QualType.flt? q = none := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
  exact slice_flt? hτ

theorem sliceAt_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    Slice.QualType.flt? q = none := by
  cases hk : Slice.QualType.flt? q with
  | none => rfl
  | some k => rw [flt?_sliceAt hk] at h; cases h

theorem isSomeAt_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    Slice.QualType.flt? q = none := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
  exact sliceAt_flt? hτ

theorem qIsPtr_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsPtr es q vo = true) : Slice.QualType.flt? q = none := by
  obtain ⟨_, h'⟩ := sliceAt_ptr h; exact sliceAt_flt? h'

theorem qIsFnPtr_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsFnPtr es q vo = true) : Slice.QualType.flt? q = none := by
  have h' : (Slice.QualType.sliceAt? es vo q).any Slice.Ty.isFnPtr = true := by cases vo <;> exact h
  obtain ⟨_, hτ⟩ := fnPtrTy_ptr h'
  exact sliceAt_flt? hτ

theorem qIsPtrFn_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Typed.qIsPtr es q vo || Typed.qIsFnPtr es q vo) = true) :
    Slice.QualType.flt? q = none :=
  (Bool.or_eq_true_iff.1 h).elim qIsPtr_flt? qIsFnPtr_flt?

theorem qIsIntTy_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsIntTy es q vo = true) : Slice.QualType.flt? q = none := by
  obtain ⟨_, h'⟩ := sliceAt_intTy h; exact sliceAt_flt? h'

theorem qIsInt_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsInt es q vo = true) : Slice.QualType.flt? q = none :=
  sliceAt_flt? (sliceAt_int h)

theorem qIsBool_flt? {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsBool es q vo = true) : Slice.QualType.flt? q = none :=
  sliceAt_flt? (sliceAt_bool h)

theorem isVoidTy_flt? {q : QualType} (h : Slice.isVoidTy q = true) : Slice.QualType.flt? q = none := by
  cases hk : Slice.QualType.flt? q with
  | none => rfl
  | some k => exact absurd (flt?_ty hk) (void_not_float h k)

theorem voidPtr_flt? {q : QualType} (h : Typed.qIsVoidPtr q = true) : Slice.QualType.flt? q = none := by
  cases hk : Slice.QualType.flt? q with
  | none => rfl
  | some k =>
    simp only [Typed.qIsVoidPtr, Bool.and_eq_true, flt?_ty hk] at h
    simp [C.fromVoidPtr] at h

theorem bitBuiltin_res {b : Builtin} {t res : Option Ty} (hb : Typed.bitBuiltinOk b t res = true) :
    res.isSome = true := by
  obtain ⟨k, rfl⟩ := bitBuiltin_arg hb
  cases b <;> simp only [Typed.bitBuiltinOk, Bool.and_eq_true, beq_iff_eq] at hb <;>
    first | (rw [hb.2]; rfl) | cases hb

/-- `ValOk` and `FltOk`. -/
theorem valOkT_styOf {es : Array EnumInfo} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty true = some t) (x : Expr t) :
    ValOk es ty (some ⟨t, x⟩) ∧ FltOk es ty (some ⟨t, x⟩) :=
  ⟨valOk_styOfT h x, fltOk_styOf h x⟩

theorem valOkT_congr {es : Array EnumInfo} {ty ty' : QualType} {r : Option AExpr}
    (hs : Slice.QualType.slice? es ty' = Slice.QualType.slice? es ty) (hf : Slice.QualType.flt? ty' = Slice.QualType.flt? ty)
    (h : ValOk es ty r ∧ FltOk es ty r) : ValOk es ty' r ∧ FltOk es ty' r :=
  ⟨valOk_congr hs h.1, fltOk_congr hf h.2⟩

theorem valOkT_none {es : Array EnumInfo} {ty : QualType} (hs : Slice.QualType.slice? es ty = none) (hf : Slice.QualType.flt? ty = none) :
    ValOk es ty none ∧ FltOk es ty none :=
  ⟨valOk_none hs, fltOk_none hf⟩

theorem valOkT_retag {es : Array EnumInfo} {ty : QualType} {t : Sty} {x y : Expr t} (h : ValOk es ty (some ⟨t, x⟩) ∧ FltOk es ty (some ⟨t, x⟩)) :
    ValOk es ty (some ⟨t, y⟩) ∧ FltOk es ty (some ⟨t, y⟩) :=
  ⟨valOk_retag h.1, fun k hk => by obtain ⟨v, hv, hs⟩ := h.2 k hk; cases hv; exact ⟨_, rfl, hs⟩⟩


/-! The same at the flag `vol` (`ValOkAt`). -/

theorem valOkAt_styOfT {es : Array EnumInfo} {vo : Bool} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty true = some t)
    (x : Expr t) : ValOkAt es vo ty (some ⟨t, x⟩) :=
  valOkAt_some fun τ hτ => by rw [styOf?_sliceAtFl hτ] at h; cases h; rfl

theorem valOkTAt_styOf {es : Array EnumInfo} {vo : Bool} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty true = some t)
    (x : Expr t) : ValOkAt es vo ty (some ⟨t, x⟩) ∧ FltOk es ty (some ⟨t, x⟩) :=
  ⟨valOkAt_styOfT h x, fltOk_styOf h x⟩

theorem valOkTAt_congr {es : Array EnumInfo} {vo : Bool} {ty ty' : QualType} {r : Option AExpr}
    (hs : Slice.QualType.sliceAt? es vo ty' = Slice.QualType.sliceAt? es vo ty)
    (hf : Slice.QualType.flt? ty' = Slice.QualType.flt? ty)
    (h : ValOkAt es vo ty r ∧ FltOk es ty r) : ValOkAt es vo ty' r ∧ FltOk es ty' r :=
  ⟨valOkAt_congr hs h.1, fltOk_congr hf h.2⟩

theorem valOkTAt_none {es : Array EnumInfo} {vo : Bool} {ty : QualType} (hs : Slice.QualType.sliceAt? es vo ty = none)
    (hf : Slice.QualType.flt? ty = none) : ValOkAt es vo ty none ∧ FltOk es ty none :=
  ⟨valOkAt_none hs, fltOk_none hf⟩

theorem valOkTAt_retag {es : Array EnumInfo} {vo : Bool} {ty : QualType} {t : Sty} {x y : Expr t}
    (h : ValOkAt es vo ty (some ⟨t, x⟩) ∧ FltOk es ty (some ⟨t, x⟩)) : ValOkAt es vo ty (some ⟨t, y⟩) ∧ FltOk es ty (some ⟨t, y⟩) :=
  ⟨valOkAt_retag h.1, fun k hk => by obtain ⟨v, hv, hs⟩ := h.2 k hk; cases hv; exact ⟨_, rfl, hs⟩⟩

/-- A floating value is of no slice type, at the flag. -/
theorem valOkAt_flt {es : Array EnumInfo} {vo : Bool} {ty : QualType} {f : C.FFmt} {x : Expr (.flt f)}
    (h : ValOkAt es vo ty (some ⟨.flt f, x⟩)) : Slice.QualType.sliceAt? es vo ty = none := by
  cases hτ : Slice.QualType.sliceAt? es vo ty with
  | none => rfl
  | some τ =>
    obtain ⟨v, hv, ht⟩ := h τ hτ
    cases hv
    exact absurd ht.symm (sty_ne_flt τ f)

/-- A lowered operand of no floating type with a floating type
contradicts `FltOk`. -/
theorem fltOk_isFlt {es : Array EnumInfo} {e : Ast.Expr} {t : Sty} {x : Expr t} (h : FltOk es e.ty (some ⟨t, x⟩))
    (ht : ∀ f, t ≠ .flt f) (hf : Typed.isFlt e = true) : False := by
  simp [Typed.isFlt, Typed.fltOf, fltOk_notFlt h ht] at hf

/-- **The result type of a lowered expression, with the flag**: with the
typing facts of `Typed` with the flag, the result has the lowered type
of the expression's slice type (`ValOk`) or of its floating type
(`FltOk`). -/
theorem lowR_valOkTAt {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) {va vo am bf : Bool} :
    ∀ (e : Ast.Expr) {n code r n'}, LowRAt X true e n code r n' → Typed.expr Y e true va vo am bf = true →
      ValOkAt Y.P.enums vo e.ty r ∧ FltOk Y.P.enums e.ty r
  | .mk node ty c l, n, code, r, n', h, ht => by
    have ht0 := ht
    simp only [Typed.expr] at ht
    change ValOkAt Y.P.enums vo ty r ∧ FltOk Y.P.enums ty r
    cases h with
    -- The atomic nodes (A5-4): the object's slice type (`valOkAt_atom`),
    -- an integer or pointer type.
    | aload _ hA _ | axchg _ hA _ | armwOld hA _ _ _ _ _ _ _ | armwNew hA _ _ _ _ _ _ _ _ =>
      cases am
      · atom_untyped ht
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        have hs : Slice.QualType.sliceAt? Y.P.enums vo ty = _ := ht.2
        obtain ⟨τ, hτ⟩ : ∃ τ, Slice.QualType.sliceAt? Y.P.enums vo ty = some τ := by
          rw [hs]; exact Option.isSome_iff_exists.mp (by clear hs; revert ht; simp only [and_imp]; intros; assumption)
        exact ⟨valOkAt_atom (hE ▸ hT ▸ hA) hs _, fltOk_none (sliceAt_flt? hτ)⟩
    | astore _ hA _ _ =>
      cases am
      · atom_untyped ht
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq] at ht
        unfold storeRes; split
        · rename_i hv; exact ⟨valOkAt_none (sliceAt_voidTy hv), fltOk_none (void_flt? hv)⟩
        · rcases ht.2 with hv | hv
          · exact ⟨valOkAt_none' (sliceAt_void hv), fltOk_none (isVoidTy_flt? hv)⟩
          · replace hv : Slice.QualType.sliceAt? Y.P.enums vo ty = _ := hv
            obtain ⟨τ, hτ⟩ : ∃ τ, Slice.QualType.sliceAt? Y.P.enums vo ty = some τ := by
              rw [hv]; exact Option.isSome_iff_exists.mp (by clear hv; revert ht; simp only [and_imp]; intros; assumption)
            exact ⟨valOkAt_atom (hE ▸ hT ▸ hA) hv _, fltOk_none (sliceAt_flt? hτ)⟩
    | afence | asfence =>
      cases am
      · atom_untyped ht
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node'] at ht
        exact ⟨valOkAt_none (sliceAt_void ht), fltOk_none (isVoidTy_flt? ht)⟩
    -- The bit-field accesses (BF-4b): of the field's declared type, an
    -- integer one, as their ordinary twins'.
    | bfload _ hacc =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      split at ht
      · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at ht; cases ht
      cases bf
      · bf_untyped ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
          obtain ⟨τ, hτ⟩ := scalarAt_of ht.1.2
          exact ⟨valOkAt_congr ht.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? (ht.2.trans hτ))⟩
        · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
          obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ht.1.2
          exact ⟨valOkAt_vm_congr ht.2 ht.1.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (vm_flt? (ht.2.trans hτ))⟩
    | bfassign _ hacc _ =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      split at ht
      · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at ht; cases ht
      cases bf
      · bf_untyped ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · obtain ⟨τ, hτ⟩ := scalarAt_of ht.1.1.1
            exact ⟨valOkAt_congr ht.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? (ht.2.trans hτ))⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            simp only [Ast.Expr.ty] at hk; rw [hk, styOf?_comp] at hs; cases hs
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ht.1.1.1
            exact ⟨valOkAt_vm_congr ht.2 ht.1.1.1 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (vm_flt? (ht.2.trans hτ))⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            simp only [Ast.Expr.ty] at hk; rw [hk, styOf?_comp] at hs; cases hs
    | bfcompound _ hacc _ _ _ _ =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      split at ht
      · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at ht; cases ht
      cases bf
      · bf_untyped ht
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.1.1.1.2
        exact ⟨valOkAt_congr ht.1.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? (ht.1.2.trans h'))⟩
    | bfincDec _ hacc _ _ =>
      obtain ⟨-, -, -, -, hs, -⟩ := bfAcc_spec hacc
      split at ht
      · rw [typed_nodeF_bf (by simp [BfNode, isBfDesig])] at ht; cases ht
      cases bf
      · bf_untyped ht
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.2
        split <;> exact ⟨valOkAt_congr ht.2.1 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? (ht.2.1.trans h'))⟩
    | @vlaSizeof _ _ sz _ _ _ _ _ _ _ hs =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
        have h1 := qIsSizeT_slice ht.2
        have h2 := qIsSizeT_slice ht.1.2
        exact valOkTAt_congr (by rw [sliceAt_of_slice h1, sliceAt_of_slice h2]) (by rw [slice_flt? h1, slice_flt? h2])
          (lowR_valOkTAt hT hE sz hs ht.1.1)
    | @vlaBoundExpr _ _ _ rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        have hv := lowR_valOkTAt hT hE rest hr ht.1.2
        rcases ht.2 with ((hv' | hv') | hv') | hv'
        · exact ⟨valOkAt_none' (sliceAt_void hv'.1), fltOk_none (isVoidTy_flt? hv'.1)⟩
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hv'.1
          exact ⟨valOkAt_vm_congr hv'.2 (hv'.2 ▸ hv'.1) hv.1, fltOk_none (vm_flt? hτ)⟩
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hv'.1
          exact ⟨valOkAt_none' (flt?_sliceAt hk), fltOk_congr (fltKind_beq.1 hv'.2) hv.2⟩
        · exact ⟨valOkAt_none' (sliceAt_compObject hv'.1), fltOk_none (compObject_flt? hv'.1)⟩
    | vmPtrAdd _ _ _ =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨valOkAt_vptrOf ht.1.1.1.2 ht.2 _, fltOk_none (vptrOf_flt? ht.1.1.1.2 ht.2)⟩
    | vmPtrDiff _ _ _ hs =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | vmPtrCompound _ _ _ _ _ =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨valOkAt_vptrOf ht.1.1.1.1.1.2 ht.2 _, fltOk_none (vptrOf_flt? ht.1.1.1.1.1.2 ht.2)⟩
    | vmPtrIncDec _ _ _ _ =>
      cases va
      · exact (typed_not_vlaNode ht0 trivial).elim
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨valOkAt_vptrOf ht.1.1.1.2 ht.2 _, fltOk_none (vptrOf_flt? ht.1.1.1.2 ht.2)⟩
    | vload _ hs _ _ _ => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | @vassign _ lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, fltKind_beq, Typed.isFlt, Typed.fltOf] at ht
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht.1.1.1.2
        have hk' := ht.2.trans hk
        exact valOkTAt_congr ((flt?_sliceAt hk').trans (flt?_sliceAt hk).symm) (hk'.trans hk.symm)
          (valOkTAt_styOf (hE ▸ hT ▸ hs) _)
      · cases va
        · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · obtain ⟨τ, hτ⟩ := scalarAt_of ht.1.1.1
            have hτ' : Slice.QualType.sliceAt? Y.P.enums vo ty = some τ := ht.2.trans hτ
            exact ⟨valOkAt_congr ht.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? hτ')⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            rw [hk, styOf?_comp] at hs; cases hs
        · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ht.1.1.1
            exact ⟨valOkAt_vm_congr ht.2 ht.1.1.1 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (vm_flt? (ht.2.trans hτ))⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            rw [hk, styOf?_comp] at hs; cases hs
    | vcompound _ _ hs hc _ _ _ _ =>
      split at ht
      · rename_i hf
        simp only [Typed.fltNode] at hf
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
        rw [flt?_ty hk, hT] at hc
        obtain ⟨_, h'⟩ := styOf_float hc; cases h'
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.1.1.1.2
        have hτ : Slice.QualType.sliceAt? Y.P.enums vo ty = some _ := ht.1.2.trans h'
        exact ⟨valOkAt_congr ht.1.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? hτ)⟩
    | vptrCompound _ _ _ _ _ _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.1.1.1.2
      exact ⟨valOkAt_sty (ht.1.2.trans hτ) _, fltOk_none (sliceAt_flt? (ht.1.2.trans hτ))⟩
    | @vincDec _ pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ _ _ =>
      split at ht
      · rename_i hf
        simp only [Typed.fltNode, Typed.isFlt, Typed.fltOf] at hf
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
        rw [flt?_ty hk, hT] at hs
        obtain ⟨_, h'⟩ := styOf_float hs; cases h'
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.2
        have hτ : Slice.QualType.sliceAt? Y.P.enums vo ty = some _ := ht.2.1.trans h'
        cases pre <;> exact ⟨valOkAt_congr ht.2.1 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? hτ)⟩
    | vptrIncDec _ _ _ _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.2
      exact ⟨valOkAt_sty (ht.2.trans hτ) _, fltOk_none (sliceAt_flt? (ht.2.trans hτ))⟩
    | intConst hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | sizeofType hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | alignofType hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | load _ hs _ => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | ptrToInt _ hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | vaArg hs _ _ => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | convInt _ _ hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | convPtr _ _ hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | ptrDiff _ _ hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | condVal _ _ _ hs _ _ => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | fconst32 hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | fconst64 hs => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | fltConv _ _ hs _ _ => exact valOkTAt_styOf (hE ▸ hT ▸ hs) _
    | arrayDecay _ =>
      split at ht
      · simp +decide [Typed.nodeF, Slice.fltConvOk] at ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_ptr ht.2 _, fltOk_none (qIsPtr_flt? ht.2)⟩
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_vptr ht.2 _, fltOk_none (vptr_flt? ht.2)⟩
    | funDecay _ =>
      split at ht
      · simp +decide [Typed.nodeF, Slice.fltConvOk] at ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_fnPtr ht.1.2 _, fltOk_none (qIsFnPtr_flt? ht.1.2)⟩
        · simp [Typed.node', Typed.intConv] at ht
    | toVoid _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact valOkTAt_none (sliceAt_void ht.2) (isVoidTy_flt? ht.2)
    | nullPtr _ _ =>
      split at ht
      · simp +decide [Typed.nodeF, Slice.fltConvOk] at ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_ptrFn ht.2 _, fltOk_none (qIsPtrFn_flt? ht.2)⟩
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_vptr ht.2 _, fltOk_none (vptr_flt? ht.2)⟩
    | nullKeep _ =>
      split at ht
      · simp +decide [Typed.nodeF, Slice.fltConvOk] at ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_ptrFn ht.2 _, fltOk_none (qIsPtrFn_flt? ht.2)⟩
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_vptr ht.2 _, fltOk_none (vptr_flt? ht.2)⟩
    | ptrPtr _ =>
      split at ht
      · simp +decide [Typed.nodeF, Slice.fltConvOk] at ht
      · cases va
        · simp only [Typed.node', Bool.and_eq_true] at ht
          rcases ptrConvTy_of ht.1.1.2 with h' | h' | h'
          · exact ⟨valOkAt_ptr h' _, fltOk_none (qIsPtr_flt? h')⟩
          · exact ⟨valOkAt_voidPtr h' _, fltOk_none (voidPtr_flt? h')⟩
          · exact ⟨valOkAt_fnPtr h' _, fltOk_none (qIsFnPtr_flt? h')⟩
        · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at ht
          rcases ht.2 with h' | h'
          · exact ⟨valOkAt_vptr h' _, fltOk_none (vptr_flt? h')⟩
          · exact ⟨valOkAt_voidPtr h'.1 _, fltOk_none (voidPtr_flt? h'.1)⟩
    | memcpyLen hv =>
      exact ⟨valOkAt_sty (τ := .int .ulong) (sliceAt_of_slice (hE ▸ (memcpyLen_spec hv).1)) _, fltOk_none (slice_flt? (hE ▸ (memcpyLen_spec hv).1))⟩
    | memcpy _ _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact ⟨valOkAt_voidPtr ht.2 _, fltOk_none (voidPtr_flt? ht.2)⟩
    | intToPtr _ =>
      split at ht
      · simp +decide [Typed.nodeF, Slice.fltConvOk] at ht
      · simp only [Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_ptr ht.2 _, fltOk_none (qIsPtr_flt? ht.2)⟩
    | unary he _ =>
      split at ht
      · rename_i hf
        simp only [Typed.fltNode] at hf
        cases ‹UnaryArith›
        · simp only [Typed.nodeF, Bool.and_eq_true] at ht
          exact (fltOk_isFlt (lowR_valOkTAt hT hE _ he ht.1.1.1).2 (fun _ h => by cases h) hf).elim
        · simp [Typed.nodeF] at ht
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        have hv := lowR_valOkTAt hT hE _ he ht.1.1.2
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.2
        exact ⟨valOkAt_retag (valOkAt_congr ht.2 hv.1), fltOk_none (sliceAt_flt? (ht.2.trans h'))⟩
    | @builtin _ b _ _ _ _ _ _ _ _ _ _ _ _ _ he hr =>
      have hnv : b ≠ .vaStart ∧ b ≠ .vaEnd := by
        constructor <;> rintro rfl <;> simp [Compile.BitOps.bitExpr?, Compile.BitOps.widthOf] at hr
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte] at ht
      rw [node'_bit hnv] at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨k, hk⟩ := bitBuiltin_arg ht.2
      have hv := (lowR_valOkTAt hT hE _ he ht.1).1
      have hb := ht.2
      have hsome := bitBuiltin_res hb
      rw [hk] at hb
      obtain ⟨-, -, hres⟩ := bitBuiltinOk_spec hb
      obtain ⟨h1, -, -⟩ := BitOps.bitExpr?_ty hr
      obtain ⟨_, hv', hs⟩ := hv _ hk
      cases hv'
      simp only [sty, Sty.int.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨valOkAt_some fun τ hτ => by rw [h1, hres τ hτ], fltOk_none (isSomeAt_flt? (vo := vo) hsome)⟩
    | vaStart _ | vaEnd _ | vaCopy _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact valOkTAt_none (sliceAt_void ht.2) (isVoidTy_flt? ht.2)
    | unreachable =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact valOkTAt_none (sliceAt_void ht.2) (isVoidTy_flt? ht.2)
    | trap =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact valOkTAt_none (sliceAt_void ht.2) (isVoidTy_flt? ht.2)
    | overflow =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact ⟨valOkAt_bool ht.2 _, fltOk_none (qIsBool_flt? ht.2)⟩
    | logNot _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
      · simp only [Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
    | toBool _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_bool ht.2 _, fltOk_none (qIsBool_flt? ht.2)⟩
      · simp only [Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_bool ht.2 _, fltOk_none (qIsBool_flt? ht.2)⟩
    | arith ha _ hk har =>
      split at ht
      · rename_i hf
        simp only [Typed.fltNode] at hf
        simp only [Typed.nodeF, Bool.and_eq_true] at ht
        have hv := (lowR_valOkTAt hT hE _ ha ht.1.1.1.1.2).2
        cases har <;> exact (fltOk_isFlt hv (fun _ h => by cases h) hf).elim
      · simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
        have hv := lowR_valOkTAt hT hE _ ha ht.1.1.1.1.2
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.2
        refine ⟨?_, fltOk_none (sliceAt_flt? (ht.2.trans h'))⟩
        cases har <;> exact valOkAt_retag (valOkAt_congr ht.2 hv.1)
    | cmpPtr _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
      · cases va
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
        · simp only [Typed.node', Bool.and_eq_true] at ht
          exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
    | cmpInt hk _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
      · cases ‹CmpKind› with
        | pointer => exact absurd rfl hk
        | _ =>
          cases va <;> (simp only [Typed.node', Bool.and_eq_true] at ht
                        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩)
    | fcmp _ _ _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
      · cases va <;> cases ‹CmpKind› <;> simp only [Typed.node', Bool.and_eq_true] at ht <;>
          exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
    | ptrAdd _ _ _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
      exact ⟨valOkAt_ptr ht.1.2 _, fltOk_none (qIsPtr_flt? ht.1.2)⟩
    | logAnd _ _ _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
      · simp only [Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
    | logOr _ _ _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
      · simp only [Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_int ht.2 _, fltOk_none (qIsInt_flt? ht.2)⟩
    | condVoid hv _ _ _ _ => exact valOkTAt_none (sliceAt_voidTy hv) (void_flt? hv)
    | comma _ hb =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, fltKind_beq] at ht
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht.1.2
        have hbk : Slice.QualType.flt? _ = some k := ht.2.trans hk
        exact valOkTAt_congr ((flt?_sliceAt hk).trans (flt?_sliceAt hbk).symm) (hk.trans hbk.symm)
          (lowR_valOkTAt hT hE _ hb ht.1.1.2)
      · rename_i hf
        simp only [Typed.fltNode, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf
        simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        refine ⟨?_, fltOk_none hf⟩
        rcases ht.2 with hv | ⟨_, hs⟩
        · exact fun τ hτ => by rw [sliceAt_void hv.1] at hτ; cases hτ
        · exact valOkAt_congr hs.symm (lowR_valOkTAt hT hE _ hb ht.1.2).1
    | addrOf _ =>
      cases va
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_ptrFn (addrOf_ty ht.1.2) _, fltOk_none (qIsPtrFn_flt? (addrOf_ty ht.1.2))⟩
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true] at ht
        exact ⟨valOkAt_ptr ht.1.2 _, fltOk_none (qIsPtr_flt? ht.1.2)⟩
    | assign _ hs _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, fltKind_beq, Typed.isFlt, Typed.fltOf] at ht
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht.1.1.1.2
        have hk' := ht.2.trans hk
        exact valOkTAt_congr ((flt?_sliceAt hk').trans (flt?_sliceAt hk).symm) (hk'.trans hk.symm)
          (valOkTAt_styOf (hE ▸ hT ▸ hs) _)
      · cases va
        · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · obtain ⟨τ, hτ⟩ := scalarAt_of ht.1.1.1
            have hτ' : Slice.QualType.sliceAt? Y.P.enums vo ty = some τ := ht.2.trans hτ
            exact ⟨valOkAt_congr ht.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? hτ')⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            rw [hk, styOf?_comp] at hs; cases hs
        · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht.2 with ht | ha
          · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ht.1.1.1
            exact ⟨valOkAt_vm_congr ht.2 ht.1.1.1 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (vm_flt? (ht.2.trans hτ))⟩
          · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec ha
            rw [hk, styOf?_comp] at hs; cases hs
    | assignAgg _ hk hlv _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, Typed.isFlt] at ht
        obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp ht.1.1.1.2
        rw [flt?_ty hκ] at hk; cases hk
      · cases va
        · have hnb := LowLAt.not_bf hlv; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true] at ht
          obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec (ht.2.resolve_left fun h => by
            obtain ⟨τ, hτ⟩ := scalarAt_of h.1.1.1
            rw [sliceAt_comp hk] at hτ; cases hτ)
          exact ⟨valOkAt_none (sliceAt_comp hty), fltOk_none (by
            obtain ⟨t, q, w⟩ := ty; simp only [QualType.ty] at hty; subst hty; rfl)⟩
        · have hnb := LowLAt.not_bf hlv; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, Bool.or_eq_true] at ht
          obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec (ht.2.resolve_left fun h => by
            have h1 := h.1.1.1; simp [Typed.vtyOf, vmSlice_comp hk] at h1)
          exact ⟨valOkAt_none (sliceAt_comp hty), fltOk_none (by
            obtain ⟨t, q, w⟩ := ty; simp only [QualType.ty] at hty; subst hty; rfl)⟩
    | compound _ _ hs hc _ _ _ =>
      split at ht
      · rename_i hf
        simp only [Typed.fltNode] at hf
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
        rw [flt?_ty hk, hT] at hc
        obtain ⟨_, h'⟩ := styOf_float hc; cases h'
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.1.1.1.2
        have hτ : Slice.QualType.sliceAt? Y.P.enums vo ty = some _ := ht.1.2.trans h'
        exact ⟨valOkAt_congr ht.1.2 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? hτ)⟩
    | ptrCompound _ _ _ _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.1.1.1.2
      exact ⟨valOkAt_sty (ht.1.2.trans hτ) _, fltOk_none (sliceAt_flt? (ht.1.2.trans hτ))⟩
    | incDec _ hs _ _ _ =>
      rename_i pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      split at ht
      · rename_i hf
        simp only [Typed.fltNode, Typed.isFlt, Typed.fltOf] at hf
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
        rw [flt?_ty hk, hT] at hs
        obtain ⟨_, h'⟩ := styOf_float hs; cases h'
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true, beq_iff_eq] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.2
        have hτ : Slice.QualType.sliceAt? Y.P.enums vo ty = some _ := ht.2.1.trans h'
        cases pre <;> exact ⟨valOkAt_congr ht.2.1 (valOkAt_styOfT (hE ▸ hT ▸ hs) _), fltOk_none (sliceAt_flt? hτ)⟩
    | ptrIncDec _ _ =>
      simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      replace ht := ht.1
      obtain ⟨τ, hτ⟩ := ptrAt_of ht.1.2
      exact ⟨valOkAt_sty (ht.2.trans hτ) _, fltOk_none (sliceAt_flt? (ht.2.trans hτ))⟩
    | fneg he _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, fltKind_beq, Typed.isFlt, Typed.fltOf] at ht
        have hv := lowR_valOkTAt hT hE _ he ht.1.1.1
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht.1.1.2
        have hk' := ht.2.trans hk
        exact valOkTAt_retag (valOkTAt_congr ((flt?_sliceAt hk').trans (flt?_sliceAt hk).symm) (hk'.trans hk.symm) hv)
      · simp only [Typed.node', Bool.and_eq_true] at ht
        have hv := (lowR_valOkTAt hT hE _ he ht.1.1.2).1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.2
        exact absurd (valOkAt_flt hv) (by rw [h']; simp)
    | farith ha _ _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, fltKind_beq, Typed.isFlt, Typed.fltOf] at ht
        have hv := lowR_valOkTAt hT hE _ ha ht.1.1.1.1.2
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht.1.1.2
        have hk' := ht.2.trans hk
        exact valOkTAt_retag (valOkTAt_congr ((flt?_sliceAt hk').trans (flt?_sliceAt hk).symm) (hk'.trans hk.symm) hv)
      · simp only [Typed.node', Bool.and_eq_true] at ht
        have hv := (lowR_valOkTAt hT hE _ ha ht.1.1.1.1.2).1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.2
        exact absurd (valOkAt_flt hv) (by rw [h']; simp)
    | fcompound _ _ hs hc _ _ _ _ _ _ =>
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, beq_iff_eq, fltKind_beq, Typed.sameVal] at ht
        exact valOkTAt_congr ht.1.1.2.1 ht.1.1.2.2 (valOkTAt_styOf (hE ▸ hT ▸ hs) _)
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := sliceAt_intTy ht.1.1.2
        rw [hT, hE, styOf?_sliceAtFl h'] at hc
        exact absurd hc (by simp [sty_ne_flt])
    | fincDec _ hs _ _ _ =>
      rename_i pre _ _ _ _ _ _ _ _ _ _ _ _ _ _
      split at ht
      · simp only [Typed.nodeF, Bool.and_eq_true, fltKind_beq, Typed.isFlt, Typed.fltOf] at ht
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht.1.1.1.2
        have hk' := ht.2.trans hk
        cases pre <;>
          exact valOkTAt_congr ((flt?_sliceAt hk').trans (flt?_sliceAt hk).symm) (hk'.trans hk.symm)
            (valOkTAt_styOf (hE ▸ hT ▸ hs) _)
      · have hnb := LowLAt.not_bf ‹LowLAt _ _ _ _ _ _ _›; simp only [Typed.node', bf_nb, hnb, Bool.and_eq_true] at ht
        replace ht := ht.1
        obtain ⟨_, h'⟩ := intTyAt_of ht.1.1.1.2
        rw [hT, hE, styOf?_sliceAtFl h'] at hs
        exact absurd hs (by simp [sty_ne_flt])
    | callVoid _ _ hsig hr =>
      cases va <;>
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.retMatches,
          Bool.and_eq_true, beq_iff_eq, fltKind_beq] at ht
        have hv := (sigOfT_ret (hE ▸ hT ▸ hsig)).2 hr
        rw [Frontend.Slice.callType_ret] at hv
        have hs := ht.1.1.1.2.1.1
        have hf := ht.1.1.1.2.1.2
        exact valOkTAt_none (hs.symm.trans (sliceAt_voidTy hv)) (hf.symm.trans (void_flt? hv))
    | callVal _ _ hsig hr =>
      cases va <;>
      · simp only [Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.retMatches,
          Bool.and_eq_true, beq_iff_eq, fltKind_beq] at ht
        have hv := (sigOfT_ret (hE ▸ hT ▸ hsig)).1 _ hr
        rw [Frontend.Slice.callType_ret] at hv
        exact valOkTAt_congr ht.1.1.1.2.1.1.symm ht.1.1.1.2.1.2.symm (valOkTAt_styOf hv _)

end VerifiedCC.Proof.Lower
