import VerifiedCCSpec.Frontend.Slice
import VerifiedCC.Frontend.ElemFacts

/-!
# The variably modified views agree with the slice types elsewhere

`Slice.QualType.vmSlice?` (pre-7b-4b, docs/design/VLA.md, section 3.1)
is `QualType.slice?` on every type that is not variably modified: with
its run-time lengths (`Ty.vla`) filtered out, the two are equal, and so
are `vmElem?` and `elem?`.
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend.Ast VerifiedCC.Frontend.Slice

private theorem filter_map_noVla {o : Option Ty} {f : Ty → Ty} (hf : ∀ t, (f t).hasVla = t.hasVla) :
    (o.map f).filter (fun x => !x.hasVla) = (o.filter (fun x => !x.hasVla)).map f := by
  cases o with
  | none => rfl
  | some t => simp only [Option.map_some, Option.filter_some, hf]; split <;> rfl

private theorem filter_vla_none {o : Option Ty} : (o.map Ty.vla).filter (fun x => !x.hasVla) = none := by
  cases o <;> simp [Ty.hasVla]

mutual
theorem cvmSlice_eq {es : Array EnumInfo} : ∀ t : CType, (CType.vmSlice? es t).filter (fun x => !x.hasVla) = CType.slice? es t
  | .int k => by simp only [CType.vmSlice?, CType.slice?]; split <;> simp [Ty.hasVla]
  | .pointer (.mk .void q _) => by simp only [CType.vmSlice?, CType.slice?]; split <;> simp [Ty.hasVla]
  | .pointer (.mk (.composite c) q _) => by simp only [CType.vmSlice?, CType.slice?]; split <;> simp [Ty.hasVla]
  | .pointer (.mk (.int k) q a) => by
    show ((QualType.vmElem? es (.mk (.int k) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.int k) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.enum k) q a) => by
    show ((QualType.vmElem? es (.mk (.enum k) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.enum k) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.float k) q a) => by
    show ((QualType.vmElem? es (.mk (.float k) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.float k) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.complex k) q a) => by
    show ((QualType.vmElem? es (.mk (.complex k) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.complex k) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.pointer p) q a) => by
    show ((QualType.vmElem? es (.mk (.pointer p) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.pointer p) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.array e n) q a) => by
    show ((QualType.vmElem? es (.mk (.array e n) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.array e n) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.function (.mk r ps v p)) q a) => by
    simp only [CType.vmSlice?, CType.slice?]
    split
    · split <;> simp [Option.filter, Ty.hasVla]
    · rfl
  | .pointer (.mk .nullptr q a) => by
    show ((QualType.vmElem? es (.mk .nullptr q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk .nullptr q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .pointer (.mk (.atomic b s x) q a) => by
    show ((QualType.vmElem? es (.mk (.atomic b s x) q a)).map Ty.ptr).filter _ = (QualType.elem? es (.mk (.atomic b s x) q a)).map Ty.ptr
    rw [filter_map_noVla (f := Ty.ptr) (fun _ => rfl), vmElem_eq]
  | .enum e => by
    simp only [CType.vmSlice?, CType.slice?]; cases enumSliceKind? es e <;> simp [Ty.hasVla]
  | .void | .float _ | .complex _ | .array _ _ | .function _ | .composite _ | .nullptr
  | .atomic .. => by simp [CType.vmSlice?, CType.slice?]

theorem vmElem_eq {es : Array EnumInfo} : ∀ q : QualType, (QualType.vmElem? es q).filter (fun x => !x.hasVla) = QualType.elem? es q
  | .mk (.array e (.fixed n)) q _ => by
    rcases notComp_or e with ⟨c, q', w', rfl⟩ | hc
    · rw [vmElem_arr_comp, elem_arr_comp]; split <;> simp [Ty.hasVla]
    · rw [vmElem_arr hc, elem_arr hc]; split
      · rw [filter_map_noVla (f := (Ty.arr · n)) (fun _ => rfl), vmElem_eq e]
      · rfl
  | .mk (.array e (.variable _)) q _ => by
    simp only [QualType.vmElem?, QualType.elem?]; split
    · simp [filter_vla_none, CType.slice?]
    · rfl
  | .mk (.array e .unspecified) q _ => by
    simp only [QualType.vmElem?, QualType.elem?]; split
    · simp [filter_vla_none, CType.slice?]
    · rfl
  | .mk (.array e .incomplete) q _ => by simp [QualType.vmElem?, QualType.elem?, CType.vmSlice?, CType.slice?]
  | .mk (.float .float) q _ | .mk (.float .double) q _ => by
    simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [Ty.hasVla]
  | .mk (.float .longDouble) q _ => by simp [QualType.vmElem?, QualType.elem?, CType.vmSlice?, CType.slice?]
  | .mk .void q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk (.int k) q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk (.enum k) q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk (.complex k) q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk (.pointer p) q _ => by
    simp only [QualType.vmElem?, QualType.elem?]; split
    · exact cvmSlice_eq (.pointer p)
    · rfl
  | .mk (.function f) q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk (.composite c) q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk .nullptr q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
  | .mk (.atomic b s x) q _ => by simp only [QualType.vmElem?, QualType.elem?]; split <;> simp [cvmSlice_eq]
end

/-- `vmSlice?` is `slice?` on a type that is not variably modified: the
two agree once the run-time lengths (`Ty.vla`) are filtered out. -/
theorem vmSlice_eq {es : Array EnumInfo} (q : QualType) :
    (QualType.vmSlice? es q).filter (fun x => !x.hasVla) = QualType.slice? es q := by
  cases q with
  | mk t q _ =>
    simp only [QualType.vmSlice?, QualType.slice?]; split
    · exact cvmSlice_eq t
    · rfl

end VerifiedCC.Proof.WellTyped
