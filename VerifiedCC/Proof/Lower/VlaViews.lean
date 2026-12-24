/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.VmSlice
import VerifiedCC.Proof.Lower.SliceV

/-!
# The variably modified views and the slice types at the flag `vol`

Milestone 9, PR 2b-i (docs/design/VLA.md section 10). With its flag
`vla`, `Typed` types values at their variably modified views
(`Slice.QualType.vmSlice?`). A view without a run-time length is the
slice type (`WellTyped.vmSlice_eq`), at either flag `vol`
(`sliceAt_of_slice`); a view with one, a pointer to a variable length
array, has no slice type at either flag (`sliceAt_vm_vla`): neither
`slice?` nor `sliceV?` admits a run-time length. So the lowered value of
an expression typed at a view has its lowered type wherever `ValOkAt`
asks one (`sliceAt_vm`, `sliceAt_vm_congr`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Frontend.Slice

mutual
/-- A view with a run-time length has no `CType.sliceV?`. -/
theorem cvm_vla_sliceV : ∀ (t : CType) {τ : Ty}, CType.vmSlice? t = some τ → τ.hasVla = true →
    CType.sliceV? t = none
  | .int k, τ, h, hv => by
    simp only [CType.vmSlice?] at h; split at h <;> cases h; simp [Ty.hasVla] at hv
  | .pointer (.mk .void q _), τ, h, hv => by
    simp only [CType.vmSlice?] at h; split at h <;> cases h; simp [Ty.hasVla] at hv
  | .pointer (.mk (.composite c) q _), τ, h, hv => by
    simp only [CType.vmSlice?] at h; split at h <;> cases h; simp [Ty.hasVla] at hv
  | .pointer (.mk (.function (.mk r ps v p)) q _), τ, h, hv => by
    simp only [CType.vmSlice?] at h
    split at h
    · split at h
      · cases h; simp [Ty.hasVla] at hv
      · cases h
    · cases h
  | .pointer (.mk (.int k) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.int k) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.int k) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk (.enum k) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.enum k) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.enum k) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk (.float k) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.float k) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.float k) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk (.complex k) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.complex k) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.complex k) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk (.pointer p) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.pointer p) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.pointer p) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk (.array e n) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.array e n) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.array e n) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk .nullptr q a), τ, h, hv => by
    change (QualType.vmElem? (.mk .nullptr q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk .nullptr q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .pointer (.mk (.atomic b s x) q a), τ, h, hv => by
    change (QualType.vmElem? (.mk (.atomic b s x) q a)).map Ty.ptr = some τ at h
    change (QualType.elemV? (.mk (.atomic b s x) q a)).map Ty.ptr = none
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [vmElem_vla_elemV _ hσ hv]; rfl
  | .void, _, h, _ | .enum _, _, h, _ | .float _, _, h, _ | .complex _, _, h, _ | .array _ _, _, h, _
  | .function _, _, h, _ | .composite _, _, h, _ | .nullptr, _, h, _ | .atomic .., _, h, _ => by
    simp [CType.vmSlice?] at h

/-- A view with a run-time length has no `QualType.elemV?`. -/
theorem vmElem_vla_elemV : ∀ (q : QualType) {τ : Ty}, QualType.vmElem? q = some τ → τ.hasVla = true →
    QualType.elemV? q = none
  | .mk (.array e (.fixed n)) q _, τ, h, hv => by
    rcases notComp_or e with ⟨c, q', w', rfl⟩ | hc
    · rw [vmElem_arr_comp] at h; split at h <;> cases h; simp [Ty.hasVla] at hv
    · rw [vmElem_arr hc] at h; rw [elemV_arr hc]
      split at h
      · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [vmElem_vla_elemV e hσ hv]; split <;> rfl
      · cases h
  | .mk (.array e (.variable _)) q _, _, _, _ | .mk (.array e .unspecified) q _, _, _, _
  | .mk (.array e .incomplete) q _, _, _, _ => by
    simp only [QualType.elemV?]; split <;> simp [CType.sliceV?]
  | .mk (.float .float) q _, τ, h, hv | .mk (.float .double) q _, τ, h, hv => by
    simp only [QualType.vmElem?] at h; split at h <;> cases h; simp [Ty.hasVla] at hv
  | .mk (.float .longDouble) q _, τ, h, _ => by simp [QualType.vmElem?, CType.vmSlice?] at h
  | .mk .void q _, τ, h, hv | .mk (.int _) q _, τ, h, hv | .mk (.enum _) q _, τ, h, hv
  | .mk (.complex _) q _, τ, h, hv | .mk (.function _) q _, τ, h, hv | .mk (.composite _) q _, τ, h, hv
  | .mk .nullptr q _, τ, h, hv | .mk (.atomic ..) q _, τ, h, hv => by
    simp only [QualType.vmElem?] at h; split at h
    · simp [CType.vmSlice?] at h
      all_goals first
        | (obtain ⟨-, rfl⟩ := h; simp [Ty.hasVla] at hv)
        | (subst h; simp [Ty.hasVla] at hv)
    · cases h
  | .mk (.pointer p) q _, τ, h, hv => by
    simp only [QualType.vmElem?] at h; simp only [QualType.elemV?]
    split at h
    · split
      · exact cvm_vla_sliceV (.pointer p) h hv
      · rfl
    · cases h
end

/-- **A view with a run-time length has no slice type** at either flag
`vol`. -/
theorem sliceAt_vm_vla {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.vmSlice? q = some τ)
    (hv : τ.hasVla = true) : Slice.QualType.sliceAt? vo q = none := by
  cases vo
  · show Slice.QualType.slice? q = none
    rw [← WellTyped.vmSlice_eq, h]; simp [hv]
  · obtain ⟨t, qs, w⟩ := q
    simp only [Slice.QualType.vmSlice?] at h
    show Slice.QualType.sliceV? _ = none
    simp only [Slice.QualType.sliceV?]
    split at h
    · split
      · exact cvm_vla_sliceV t h hv
      · rfl
    · cases h

/-- **A view is the slice type at the flag `vol`** once the run-time
lengths are filtered out. -/
theorem sliceAt_vm {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.vmSlice? q = some τ) :
    Slice.QualType.sliceAt? vo q = (some τ).filter (fun x => !x.hasVla) := by
  cases hv : τ.hasVla
  · have : Slice.QualType.slice? q = some τ := by rw [← WellTyped.vmSlice_eq, h]; simp [Option.filter, hv]
    rw [sliceAt_of_slice this]; simp [Option.filter, hv]
  · rw [sliceAt_vm_vla h hv]; simp [Option.filter, hv]

/-- Two types of one view have one slice type at the flag `vol`. -/
theorem sliceAt_vm_congr {vo : Bool} {a b : QualType} (h : Slice.QualType.vmSlice? a = Slice.QualType.vmSlice? b)
    (hb : (Slice.QualType.vmSlice? b).isSome = true) :
    Slice.QualType.sliceAt? vo a = Slice.QualType.sliceAt? vo b := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hb
  rw [sliceAt_vm hτ, sliceAt_vm (h.trans hτ)]

/-! ### The value of a lowered expression typed at a view -/

/-- A pointer view: every slice type of it at the flag is a pointer's. -/
theorem sty_of_vmPtr {vo : Bool} {q : QualType} {σ τ : Ty} (h : Slice.QualType.vmSlice? q = some (.ptr σ))
    (hτ : Slice.QualType.sliceAt? vo q = some τ) : sty τ = .ptr := by
  rw [sliceAt_vm h] at hτ
  simp only [Option.filter] at hτ
  split at hτ <;> cases hτ; rfl

theorem valOkAt_vmPtr {vo : Bool} {q : QualType} {σ : Ty} (h : Slice.QualType.vmSlice? q = some (.ptr σ))
    (x : Expr .ptr) : ValOkAt vo q (some ⟨.ptr, x⟩) :=
  valOkAt_some fun _ hτ => (sty_of_vmPtr h hτ).symm

/-- A pointer of the slice with the variably modified views
(`Typed.qIsVPtr`). -/
theorem valOkAt_vptr {vo : Bool} {q : QualType} (h : Typed.qIsVPtr q = true) (x : Expr .ptr) :
    ValOkAt vo q (some ⟨.ptr, x⟩) := by
  unfold Typed.qIsVPtr at h
  split at h
  · exact valOkAt_vmPtr (by assumption) x
  · cases h

/-- A value at the view of a pointer operand (`Typed.isVPtr`). -/
theorem valOkAt_vptrOf {vo : Bool} {q : QualType} {p : Ast.Expr} (hp : Typed.isVPtr p = true)
    (h : Slice.QualType.vmSlice? q = Typed.vtyOf p) (x : Expr .ptr) : ValOkAt vo q (some ⟨.ptr, x⟩) := by
  unfold Typed.isVPtr at hp
  split at hp
  · rename_i σ hσ; exact valOkAt_vmPtr (h.trans hσ) x
  · cases hp

/-- Two types of one view: their values agree at the flag. -/
theorem valOkAt_vm_congr {vo : Bool} {ty ty' : QualType} {r : Option AExpr}
    (h : Slice.QualType.vmSlice? ty = Slice.QualType.vmSlice? ty') (hs : (Slice.QualType.vmSlice? ty').isSome = true)
    (hr : ValOkAt vo ty' r) : ValOkAt vo ty r :=
  valOkAt_congr (sliceAt_vm_congr h hs) hr

/-- A structure or union object, or an array of them, has no slice type. -/
theorem sliceAt_compObject {vo : Bool} {q : QualType} (h : (Slice.QualType.compObject? q).isSome = true) :
    Slice.QualType.sliceAt? vo q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | composite c => exact sliceAt_comp rfl
  | array e n =>
    cases vo <;> simp [Slice.QualType.sliceAt?, Slice.QualType.slice?, Slice.QualType.sliceV?,
      Slice.CType.slice?, Slice.CType.sliceV?]
  | _ => simp [Slice.QualType.compObject?] at h

/-- A `size_t` of the target (`Typed.qIsSizeT`) is that slice type. -/
theorem qIsSizeT_slice {T : Target} {q : QualType} (h : Typed.qIsSizeT T q = true) :
    Slice.QualType.slice? q = some (.int T.sizeT) := by
  simpa [Typed.qIsSizeT] using h

/-- A type with no slice type at the flag: any value. -/
theorem valOkAt_none' {vo : Bool} {ty : QualType} {r : Option AExpr} (h : Slice.QualType.sliceAt? vo ty = none) :
    ValOkAt vo ty r :=
  fun τ hτ => by rw [h] at hτ; cases hτ

/-- A structure or union has no view. -/
theorem vmSlice_comp {q : QualType} {c : Nat} (h : q.ty = .composite c) : Slice.QualType.vmSlice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h
  simp only [Slice.QualType.vmSlice?, Slice.CType.vmSlice?]; split <;> rfl

/-- A view is no floating type. -/
theorem vm_flt? {q : QualType} {τ : Ty} (h : Slice.QualType.vmSlice? q = some τ) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | float k =>
    simp only [Slice.QualType.vmSlice?, Slice.CType.vmSlice?] at h; split at h <;> cases h
  | _ => simp [Slice.QualType.flt?]

theorem vptr_flt? {q : QualType} (h : Typed.qIsVPtr q = true) : Slice.QualType.flt? q = none := by
  unfold Typed.qIsVPtr at h; split at h
  · exact vm_flt? (by assumption)
  · cases h

theorem vptrOf_flt? {q : QualType} {p : Ast.Expr} (hp : Typed.isVPtr p = true)
    (h : Slice.QualType.vmSlice? q = Typed.vtyOf p) : Slice.QualType.flt? q = none := by
  unfold Typed.isVPtr at hp; split at hp
  · rename_i σ hσ; exact vm_flt? (h.trans hσ)
  · cases hp

/-- A structure or union object, or an array of them, is no floating type. -/
theorem compObject_flt? {q : QualType} (h : (Slice.QualType.compObject? q).isSome = true) :
    Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | float k => simp [Slice.QualType.compObject?] at h
  | _ => simp [Slice.QualType.flt?]

/-! ### `void` has no view -/

theorem vmSlice_void {q : QualType} (h : q.ty = .void) : Slice.QualType.vmSlice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h
  simp only [Slice.QualType.vmSlice?, Slice.CType.vmSlice?]; split <;> rfl

theorem flt?_void {q : QualType} (h : q.ty = .void) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h; rfl

theorem compObject_void {q : QualType} (h : q.ty = .void) : Slice.QualType.compObject? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h; rfl

theorem void_ne_slice {q : QualType} {τ : Ty} (h : q.ty = .void) (hs : Slice.QualType.slice? q = some τ) : False := by
  rw [← WellTyped.vmSlice_eq, vmSlice_void h] at hs; cases hs

theorem voidTy_ty {q : QualType} (h : Slice.isVoidTy q = true) : q.ty = .void := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp [Slice.isVoidTy] at h; rfl

/-- A pointer operand of the slice with the views has a view. -/
theorem vptr_vty {p : Ast.Expr} (h : Typed.isVPtr p = true) : Typed.vtyOf p ≠ none := by
  unfold Typed.isVPtr at h; split at h
  · rename_i σ hσ; rw [hσ]; simp
  · cases h

end VerifiedCC.Proof.Lower
