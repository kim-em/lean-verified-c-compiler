/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Assemble
import VerifiedCC.Proof.Lower.SliceFactsCheck
import VerifiedCC.Proof.Lower.Total
import VerifiedCC.C.ObjDefs
import VerifiedCC.Proof.Lower.VolFree

/-!
# The facts of the first slice

`sliceFacts_setting`: units that lower at the flag `fl` (`LowersAt`,
each unit by `lowerKAt fl`, retaining its list)
have the facts of the first slice the step lemmas take:

* `DefsOK`: every definition's
  parameters' ABI types (as the caller passes them) lower to the
  lowered parameters' types (a function pointer's, since fn-ptr F3b-i,
  marked as one, C's `fnPtr` chunk, lowered to `ptr`), its
  parameters are bound as the lowering binds them (`ParamOK`: the slot of
  the name, by the distinct names of `Typed.func`; the type passed of
  the declared type's slice type, `Slice.checkFunction`; the natural
  alignment, `Slice.checkAlign`), its objects are described by the
  slot declarations (`SlotsOK`), and its parameters have positive sizes;
* `RetsOK`: a lowered function's C result type lowers to its own;
* `ObjsPos`: every definition's parameters and locals are objects of
  the slice (`Slice.checkLocal`), of positive sizes (`object_size`);
* `objPos_init`: the startup memory's objects have positive sizes: the
  units' (`TypedAt fl`), the environment's (`InitMem`).

The facts of a definition come from `Slice.checkAt fl` (which
`lowerAt fl` decides, `SliceFactsCheck.lean`), `TypedAt fl` (which
`lowerAt fl` checks), and
the lowered function's shape (`func_slot`, `func_param`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

namespace SF

open SliceCheck

/-! ### Lists -/

theorem pw_length {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β}, Pw R l r → l.length = r.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [pw_length h]

theorem pw_index {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : Pw R l r) {i : Nat} {a : α} {b : β}
    (ha : l[i]? = some a) (hb : r[i]? = some b) : R a b := by
  rcases pw_getElem? h i with ⟨h1, -⟩ | ⟨a', b', h1, h2, hR⟩
  · rw [h1] at ha; cases ha
  · rw [ha] at h1; rw [hb] at h2; cases h1; cases h2; exact hR

theorem pw_of_index {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β}, l.length = r.length →
    (∀ (i : Nat) (a : α) (b : β), l[i]? = some a → r[i]? = some b → R a b) → Pw R l r
  | [], [], _, _ => .nil
  | a :: l, b :: r, hl, h =>
    .cons (h 0 a b rfl rfl) (pw_of_index (by simpa using hl) fun i a b ha hb => h (i + 1) a b ha hb)
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem some_of_length {α β : Type} {l : List α} {r : List β} (hl : l.length = r.length) {i : Nat} {a : α}
    (ha : l[i]? = some a) : ∃ b, r[i]? = some b := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ha
  exact ⟨r[i]'(hl ▸ hi), List.getElem?_eq_getElem _⟩

theorem zipIdx_some {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : l.zipIdx[i]? = some (a, i) := by
  simp [List.getElem?_zipIdx, h]

/-- The first index of a name, among distinct names. -/
theorem findIdx_name {vars : List LocalVar} (hn : (vars.map (·.name)).Nodup) {i : Nat} {v : LocalVar}
    (hv : vars[i]? = some v) : vars.findIdx? (·.name == v.name) = some i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hi, by simp, fun j hj he => ?_⟩
  simp only [beq_iff_eq] at he
  have := List.Nodup.eq_of_getElem_eq hn (i := j) (j := i) (by simp; omega) (by simpa using hi) (by simpa using he)
  omega

/-- `find?` finds the element at `findIdx?`'s index. -/
theorem find_findIdx {α : Type} {l : List α} {p : α → Bool} {i : Nat} {a : α} (hi : l.findIdx? p = some i)
    (ha : l.find? p = some a) : l[i]? = some a := by
  obtain ⟨hi', hp, hlt⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  obtain ⟨hpa, j, hj, rfl, hlt'⟩ := List.find?_eq_some_iff_getElem.1 ha
  have : i = j := by
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := hlt' i h; simp [hp] at this
    · exact h
    · exact absurd hpa (hlt j h)
  subst this; simp

/-- The slot declarations, numbered by their positions. -/
theorem find_id : ∀ {l : List SlotDecl} {k : Nat}, (∀ j d, l[j]? = some d → d.id = k + j) →
    ∀ i, l.find? (·.id == k + i) = l[i]?
  | [], _, _, _ => rfl
  | d :: l, k, h, i => by
    have h0 : d.id = k := by simpa using h 0 d rfl
    have ih := find_id (l := l) (k := k + 1) fun j d' hd' => by
      have := h (j + 1) d' (by simpa using hd'); omega
    cases i with
    | zero => simp [h0]
    | succ i =>
      rw [List.find?_cons_of_neg (by simp [h0]), show k + (i + 1) = k + 1 + i by omega, ih i]; rfl

/-! ### The shape of a lowered function -/

variable {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}

theorem slots_length (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) : fn.slots.length = (funcVars body).length := by
  obtain ⟨-, -, hs, -, -⟩ := func_inv h hm
  simpa using (pw_length (forall₂_of_mapM hs)).symm

theorem params_length (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) : fn.params.length = body.params.toList.length := by
  obtain ⟨-, -, -, hp, -⟩ := func_inv h hm
  simpa using (pw_length (forall₂_of_mapM hp)).symm

/-- The slot declaration of object `i` of the function, by either
lowering (`func_slots`). -/
theorem func_slot (h : func T P.view f body fl = .ok fn) {i : Nat} {v : LocalVar} (hv : (funcVars body)[i]? = some v) :
    ∃ d, fn.slots[i]? = some d ∧ C.objSize T P.composites P.enums v.type.ty = some d.size ∧ d.id = i ∧
      d.align = C.localAlign T P.composites P.enums v ∧
      d.regLike = C.regLikeIn body v ∧ d.type = v.type := by
  obtain ⟨slots, extra, hs, he⟩ := func_slots h
  have hl : slots.length = (funcVars body).length := by simpa using (pw_length (forall₂_of_mapM hs)).symm
  obtain ⟨d, hd⟩ := some_of_length hl.symm hv
  have := pw_index (forall₂_of_mapM hs) (zipIdx_some hv) hd
  dsimp only at this
  obtain ⟨size, hsz, he'⟩ := bind_ok this
  cases he'
  have hd' : fn.slots[i]? = slots[i]? := by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1]
  rw [hd] at hd'
  exact ⟨_, hd', liftOpt_ok hsz, rfl, rfl, rfl, rfl⟩

/-- The result slot of a lowering by `funcMem`: the last slot, numbered
after the objects (`Lower.resSlot`). -/
theorem funcMem_resSlot (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    ∃ rs, Lower.resSlot T P.enums f (funcVars body).length = .ok rs ∧ fn.slots.length = (funcVars body).length + 1 ∧
      fn.slots[(funcVars body).length]? = some rs ∧ rs.id = (funcVars body).length ∧
      fn.params = (rs.id, .ptr) :: fn.params.tail := by
  rw [func_eq_mem hm] at h
  obtain ⟨slots, params, -, rs, -, hs, -, -, -, hrs, -, -, hsl, -, hp, -⟩ := funcMem_inv h
  have hl : slots.length = (funcVars body).length := by simpa using (pw_length (forall₂_of_mapM hs)).symm
  have hid : rs.id = (funcVars body).length := by
    unfold Lower.resSlot at hrs
    obtain ⟨_, -, hrs⟩ := bind_ok hrs
    obtain ⟨_, -, hrs⟩ := bind_ok hrs
    cases hrs; rfl
  refine ⟨rs, hrs, by simp [hsl, hl], by rw [hsl, ← hl]; simp, hid, by rw [hp]; rfl⟩

/-- A lowered function's parameters: the result slot's pointer first, by
`funcMem`, then parameter `i` at slot `i`, of its lowered type. -/
theorem func_params_cases (h : func T P.view f body fl = .ok fn) {q : SlotId × Sty} (hq : q ∈ fn.params) :
    (C.retInMem T P.composites P.enums f.type.ret.ty = true ∧ q = ((funcVars body).length, .ptr)) ∨
      ∃ i p, body.params.toList[i]? = some p ∧ q.1 = i ∧ styOf? P.enums T p.var.type.ty fl = some q.2 := by
  have key : ∀ params, (body.params.toList.zipIdx.mapM fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.enums T p.var.type.ty fl)
        pure (i, t)) = .ok params → q ∈ params →
      ∃ i p, body.params.toList[i]? = some p ∧ q.1 = i ∧ styOf? P.enums T p.var.type.ty fl = some q.2 := by
    intro params hp hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    obtain ⟨x, hx⟩ := some_of_length (pw_length (forall₂_of_mapM hp)).symm hi
    have := pw_index (forall₂_of_mapM hp) hx hi
    obtain ⟨t, ht, he⟩ := bind_ok this
    cases he
    rw [List.getElem?_zipIdx] at hx
    obtain ⟨p, hp', hpx⟩ := Option.map_eq_some_iff.1 hx
    cases hpx
    exact ⟨_, p, hp', by simp, liftOpt_ok ht⟩
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · exact .inr (key _ (func_inv h hm).2.2.2.1 hq)
  · obtain ⟨rs, -, -, -, hid, -⟩ := funcMem_resSlot h hm
    rw [func_eq_mem hm] at h
    obtain ⟨-, params, -, rs', -, -, hp, -, -, hrs', -, -, -, -, hps, -⟩ := funcMem_inv h
    rw [hps] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine .inl ⟨rfl, ?_⟩
      unfold Lower.resSlot at hrs'
      obtain ⟨_, -, hrs'⟩ := bind_ok hrs'
      obtain ⟨_, -, hrs'⟩ := bind_ok hrs'
      cases hrs'; rfl
    · exact .inr (key _ hp hq)

/-- The lowered parameter `i`. -/
theorem func_param (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) {i : Nat} {p : Param} (hp : body.params.toList[i]? = some p) :
    ∃ t, fn.params[i]? = some (i, t) ∧ styOf? P.enums T p.var.type.ty fl = some t := by
  obtain ⟨-, -, -, hps, -⟩ := func_inv h hm
  obtain ⟨st, hst⟩ := some_of_length (params_length h hm).symm hp
  have := pw_index (forall₂_of_mapM hps) (zipIdx_some hp) hst
  dsimp only at this
  obtain ⟨t, ht, he⟩ := bind_ok this
  cases he
  exact ⟨t, hst, liftOpt_ok ht⟩

/-- The slot declaration of slot `i`. -/
theorem func_slotDecl (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) {i : Nat} {v : LocalVar} (hv : (funcVars body)[i]? = some v) :
    ∃ d, slotDecl fn.slots i = some d ∧ C.objSize T P.composites P.enums v.type.ty = some d.size ∧
      d.align = C.localAlign T P.composites P.enums v ∧
      d.regLike = C.regLikeIn body v ∧ d.type = v.type := by
  obtain ⟨d, hd, hsz, -, hal, hrl, hty⟩ := func_slot h hv
  have hids : ∀ j e, fn.slots[j]? = some e → e.id = 0 + j := fun j e he => by
    obtain ⟨v', hv'⟩ := some_of_length (slots_length h hm) he
    obtain ⟨e', he', -, hid, -, -, -⟩ := func_slot h hv'
    rw [he] at he'; cases he'; rw [hid, Nat.zero_add]
  refine ⟨d, ?_, hsz, hal, hrl, hty⟩
  unfold slotDecl
  have := find_id hids i
  simp only [Nat.zero_add] at this
  rw [this, hd]

theorem funcVars_param {body : FunctionBody} {i : Nat} {p : Param} (hp : body.params.toList[i]? = some p) :
    (funcVars body)[i]? = some p.var := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hp
  unfold funcVars
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, hp]; rfl

/-! ### Types of the slice -/

open Frontend.Slice (Ty) in
theorem sliceAt_size_ty {vo : Bool} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    C.sizeOf Target.x86_64_linux es q.ty = some τ.size := by
  obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · rfl
  · simp [C.sizeOf, C.scalarSize, Frontend.Slice.enumSliceKind?_enumKind he, QualType.ty, Slice.Ty.size]
  · rfl

open Frontend.Slice (Ty) in
/-- A parameter or object of a slice type at either flag `vo` is accessed
at its lowered type's chunk (an access depends on the type alone, not on
its pointee's qualifiers). -/
theorem access_sliceAt {vo : Bool} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ)
    (hnb : τ ≠ .int .bool) (hnf : τ.isFnPtr = false) :
    C.accessOf Target.x86_64_linux es q = some (Cfg.chunkOf (sty τ), τ.size) := by
  have hn := (isFnPtr_sliceAt h).trans hnf
  obtain ⟨t, qs, w, rfl, ⟨k, hk, rfl | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · cases k <;> first | exact absurd rfl hnb | rfl | simp [Slice.intKindOk] at hk
  · rw [Frontend.Slice.accessOf_enum_slice he]
    cases k <;> first | exact absurd rfl hnb | rfl | simp [Slice.intKindOk] at hk
  · obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> first | rfl | simp [isFnPtr, QualType.ty] at hn

open Frontend.Slice (Ty) in
/-- A parameter or object of a pointer to a function type of the slice,
at either flag `vo`, is accessed at C's `fnPtr` chunk, and lowered to
`ptr`. -/
theorem access_sliceFnAt {vo : Bool} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ)
    (hf : τ.isFnPtr = true) :
    C.accessOf Target.x86_64_linux es q = some (.fnPtr, τ.size) ∧ sty τ = .ptr := by
  have hn := (isFnPtr_sliceAt h).trans hf
  obtain ⟨t, qs, w, rfl, ⟨k, hk, -, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · simp [Slice.Ty.isFnPtr] at hf
  · obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> first | exact ⟨rfl, rfl⟩ | simp [isFnPtr, QualType.ty] at hn

open Frontend.Slice (Ty) in
/-- **A type the same as a slice type at either flag `vo` up to typedef
names** (a parameter's received type, `Slice.checkFunction`) lowers as
it, is a pointer to a function as it is, and is converted at entry as
itself. -/
theorem incoming_sliceAt {es : Array EnumInfo} {vo fl : Bool} {T : Target} {q : QualType} {a : CType} {τ : Ty}
    (h : Slice.QualType.sliceAt? es vo q = some τ) (he : a.erase = q.ty.erase) :
    styOf? es Target.x86_64_linux a fl = some (sty τ) ∧ isFnPtr a = τ.isFnPtr ∧
      ∀ es, C.entryVal T es a q.ty = C.entryVal T es a a := by
  have hs := styOf?_sliceAtFl (fl := fl) h
  have hf := isFnPtr_sliceAt h
  obtain ⟨t, qs, w, rfl, ⟨k, hk, rfl | ⟨e, rfl, -⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · simp only [QualType.ty, CType.erase] at he hs hf
    cases a <;> simp [CType.erase] at he
    subst he
    exact ⟨hs, hf, fun _ => rfl⟩
  · simp only [QualType.ty, CType.erase] at he hs hf
    cases a <;> simp [CType.erase] at he
    subst he
    exact ⟨hs, hf, fun _ => rfl⟩
  · simp only [QualType.ty, CType.erase] at he hs hf
    cases a <;> simp [CType.erase] at he
    refine ⟨by cases fl <;> exact hs, ?_, fun _ => by funext v; cases v <;> rfl⟩
    rw [← WellTyped.isFnPtr_erase, CType.erase, he, ← CType.erase, WellTyped.isFnPtr_erase, ← hf]

/-! ### The facts of a definition -/

/-- **A local `Slice.checkLocal` admits of a slice type at either flag
`vo` has that type's alignment**: an object type of the first slice's
(`checkAlign`'s `object?` arm), or, at `true`, a pointer to volatile or
to a function over one (`sliceP?`'s arm, #1190 (a)). -/
theorem sliceAt_local_align {es : Array EnumInfo} {fl vo : Bool} {fn : String} {v : LocalVar}
    (h : (Slice.checkLocal es fn v fl).rejections.isEmpty = true) {τ : Frontend.Slice.Ty}
    (hτ : Slice.QualType.sliceAt? es vo v.type = some τ) : v.align = τ.size := by
  cases hs : Slice.QualType.slice? es v.type with
  | some τ' =>
    rw [sliceAt_of_slice hs] at hτ; cases hτ
    rcases check_align_object h (object_of_slice hs) with h | ⟨⟨h, -⟩, -⟩
    · exact h
    · omega
  | none =>
    cases vo
    · change Slice.QualType.slice? es v.type = some τ at hτ; rw [hs] at hτ; cases hτ
    obtain ⟨t, qs, w, hq, hsh⟩ := sliceAt_shape hτ
    have ho : Slice.QualType.object? es v.type = none := by
      rw [hq] at hs ⊢
      rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> simp [Slice.QualType.object?, hs]
    have hc : Slice.QualType.compObject? v.type = none := by
      rw [hq]; rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> simp [Slice.QualType.compObject?]
    have hf : Slice.QualType.flt? v.type = none := by
      rw [hq]; rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> simp [Slice.QualType.flt?]
    simp only [Slice.checkLocal, rej_append, isEmpty_append] at h
    have h1 := h.1.2
    split at h1
    · simp [reject_append_ne] at h1
    simp only [Slice.checkObjTy, ho, hc] at h1
    cases hp : Slice.QualType.sliceP? es v.type with
    | none =>
      rw [hp] at h1
      cases hfn : Slice.CType.fnTyOut es v.type.ty <;> cases fl <;>
        simp [hfn, hf, Slice.typeReject, Slice.reject] at h1 <;> (split at h1 <;> simp at h1)
    | some t =>
      have := Lower.sliceV_of_sliceP hp
      change Slice.QualType.sliceV? es v.type = some τ at hτ
      rw [hτ] at this; cases this
      exact check_align_sliceP (by simp only [Slice.checkLocal, rej_append, isEmpty_append]; exact h) ho hp

/-- `DefSliceAt` without its function type's fact: what `Slice.checkAt
fl` and `Typed.checkAt fl · false vo` say of the parameters and objects
of a definition of a unit that lowers, whether or not its result is
returned in memory. -/
structure DefParamsAt (fl vo : Bool) (es : Array EnumInfo) (d : FunctionDecl) (body : FunctionBody) : Prop where
  params : ∀ p ∈ body.params.toList, (∃ τ, Slice.QualType.sliceAt? es vo p.var.type = some τ ∧
    p.incoming.ty.erase = p.var.type.ty.erase ∧ p.var.align = τ.size) ∨
    (fl = true ∧ ∃ k, Slice.QualType.flt? p.var.type = some k ∧ Slice.QualType.flt? p.incoming = some k ∧
      p.var.align = Slice.fltAlign k)
  objs : ∀ v ∈ funcVars body, ∀ n, C.sizeOf Target.x86_64_linux es v.type.ty = some n → 0 < n
  names : ((funcVars body).map (·.name)).Nodup
  nobool : ∀ p ∈ body.params.toList, Typed.qIsBool es p.var.type vo = false
  pmap : body.params.toList.map (fun p => Slice.QualType.sliceAt? es vo p.var.type) =
    (Slice.defType d body).params.map (Slice.QualType.sliceAt? es vo)
  /-- No parameter has an enumerated part (`Typed.sigTyOk`). -/
  noEnum : ∀ p ∈ body.params.toList, Slice.CType.enumHeld p.var.type.ty = false

/-- What `Slice.checkAt fl` and `Typed.checkAt fl · false vo` say of a
definition of a unit that lowers at the flags `fl` and `vo`: each
parameter is of a slice type at the flag `vo` (`sliceAt? vo`, the type
`Typed.func` gives it), received at that type up to typedef names
(`Slice.checkFunction`), at that type's alignment
(`sliceAt_local_align`), or (at `true`) of a floating type, received as
it, at its alignment (`Slice.fltAlign`). -/
structure DefSliceAt (fl vo : Bool) (es : Array EnumInfo) (d : FunctionDecl) (body : FunctionBody) : Prop where
  params : ∀ p ∈ body.params.toList, (∃ τ, Slice.QualType.sliceAt? es vo p.var.type = some τ ∧
    p.incoming.ty.erase = p.var.type.ty.erase ∧ p.var.align = τ.size) ∨
    (fl = true ∧ ∃ k, Slice.QualType.flt? p.var.type = some k ∧ Slice.QualType.flt? p.incoming = some k ∧
      p.var.align = Slice.fltAlign k)
  objs : ∀ v ∈ funcVars body, ∀ n, C.sizeOf Target.x86_64_linux es v.type.ty = some n → 0 < n
  names : ((funcVars body).map (·.name)).Nodup
  /-- No parameter is a `_Bool` (`Typed.func`). -/
  nobool : ∀ p ∈ body.params.toList, Typed.qIsBool es p.var.type vo = false
  /-- Its type is the slice's (`Typed.func`). -/
  fnTy : Typed.funTypeOk es (Slice.namedType (Slice.defType d body)) fl vo = true
  /-- Its parameters' slice types are its function type's (`Typed.func`). -/
  pmap : body.params.toList.map (fun p => Slice.QualType.sliceAt? es vo p.var.type) =
    (Slice.defType d body).params.map (Slice.QualType.sliceAt? es vo)
  /-- No parameter has an enumerated part (`Typed.sigTyOk`). -/
  noEnum : ∀ p ∈ body.params.toList, Slice.CType.enumHeld p.var.type.ty = false

/-- A type `Typed.sigTyOk` admits has a slice type at the flag. -/
theorem sliceAt_isSome_of_sigTyOk {es : Array EnumInfo} {q : QualType} {vo : Bool} (h : Typed.sigTyOk es q vo = true) :
    (Slice.QualType.sliceAt? es vo q).isSome = true := by
  cases vo <;> simp only [Typed.sigTyOk, Bool.and_eq_true] at h <;> exact h.2

/-- A parameter type `Typed.func` admits has no enumerated part. -/
theorem enumHeld_of_sigTyOk_flt {es : Array EnumInfo} {q : QualType} {vo : Bool}
    (h : Typed.sigTyOk es q vo = true ∨ (Slice.QualType.flt? q).isSome = true) : Slice.CType.enumHeld q.ty = false := by
  rcases h with h | h
  · simp only [Typed.sigTyOk, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h; rw [flt?_ty hk]; simp [Slice.CType.enumHeld]

/-- `Typed.func` at the flag, the facts `DefSliceAt` takes. -/
theorem typedFunc_facts {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl false vo = true) :
    (∀ p ∈ body.params.toList, Typed.qIsBool P.enums p.var.type vo = false) ∧ ((funcVars body).map (·.name)).Nodup ∧
      (∀ v ∈ funcVars body, ((C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).all (0 < ·)) = true) ∧
      (∀ p ∈ body.params.toList, (Slice.QualType.sliceAt? P.enums vo p.var.type).isSome ∨
        (fl = true ∧ (Slice.QualType.flt? p.var.type).isSome)) ∧
      ∀ p ∈ body.params.toList, Slice.CType.enumHeld p.var.type.ty = false := by
  cases fl with
  | false =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnb, hnames⟩, hsz⟩, hpsl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact ⟨fun p hp => by simpa using hnb p hp, hnames, fun v hv => (hsz v hv).2.2, fun p hp => .inl (sliceAt_isSome_of_sigTyOk (hpsl p hp)),
      fun p hp => enumHeld_of_sigTyOk_flt (.inl (hpsl p hp))⟩
  | true =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnb, hnames⟩, hsz⟩, hpsl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact ⟨fun p hp => by simpa using hnb p hp, hnames, fun v hv => (hsz v hv).2.2,
      fun p hp => (hpsl p hp).imp sliceAt_isSome_of_sigTyOk fun h => ⟨rfl, h⟩, fun p hp => enumHeld_of_sigTyOk_flt (hpsl p hp)⟩

theorem lowerAt_unit {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) : ∃ U, lowerKAt fl (R u) P vo = .ok U := by
  rcases hl.getElem? u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
  · rw [h1] at hP; cases hP
  · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩

/-- The units that lower at the flag are `TypedAt` it and `Scoped`. -/
theorem lowerAt_units {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us) :
    ∀ p ∈ ps, Frontend.Typed.checkAt fl p false vo = true ∧ Proof.Progress.Scoped p := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨U, hU⟩ := lowerAt_unit hl (List.getElem?_eq_getElem hu)
  exact ⟨(lowerAt_ok hU).2.1, lowerAt_scoped hU⟩

/-- A type of the slice, or a floating type, is a pointer to a function
if its slice type is one. -/
theorem isFnPtr_sliceFlt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.sigTyOk es q vo = true ∨ (Slice.QualType.flt? q).isSome = true) :
    isFnPtr q.ty = (Slice.QualType.sliceAt? es vo q).any Slice.Ty.isFnPtr := by
  cases hs : Slice.QualType.sliceAt? es vo q with
  | some τ => exact isFnPtr_sliceAt hs
  | none =>
    rcases h with h | h
    · have := sliceAt_isSome_of_sigTyOk h; rw [hs] at this; cases this
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
      rw [flt?_ty hk]; rfl

/-- The parameters' slice types of a definition `Typed.func` accepts are
its function type's. -/
theorem typedFunc_pmap {fl vo : Bool} {T : Target} {P : Program} {d : FunctionDecl} {b : FunctionBody}
    (h : Typed.func T P d b fl false vo = true) :
    b.params.toList.map (fun p => Slice.QualType.sliceAt? P.enums vo p.var.type) =
      (Slice.defType d b).params.map (Slice.QualType.sliceAt? P.enums vo) := by
  cases fl <;> cases vo <;> simp only [Typed.func, Bool.and_eq_true, beq_iff_eq] at h <;>
    first | exact h.1.1.1.1.1.1.2 | exact h.1.1.1.1.1.1.1.2

theorem defParams {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us) {u : Nat}
    {P : Program} (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) : DefParamsAt fl vo P.enums d body := by
  obtain ⟨U, hU⟩ := lowerAt_unit hl hP
  obtain ⟨hsrc, ht, -⟩ := lowerAt_ok hU
  have hc : (Slice.checkAt fl P).isEmpty = true := (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1
  have hcf := check_functionAt hc hd (by simp [hb])
  have hps := checkFunction_paramsAt hb hcf
  have htf : Typed.func Target.x86_64_linux P d body fl false vo = true := by
    have := Frontend.Typed.checkAt_funcs ht d hd; rw [hb] at this; exact this
  obtain ⟨hnb, hnames, hsz, hpsl, hne⟩ := typedFunc_facts htf
  refine ⟨fun p hp => ?_, fun v hv' n hn => ?_, hnames, hnb, typedFunc_pmap htf, hne⟩
  · obtain ⟨hloc, -, hfi⟩ := hps p hp
    rcases hpsl p hp with hs | ⟨rfl, hf⟩
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      exact .inl ⟨τ, hτ, checkFunction_paramsErase hb hcf p hp,
        sliceAt_local_align hloc hτ⟩
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
      exact .inr ⟨rfl, k, hk, (hfi rfl).trans hk, check_align_flt hloc hk⟩
  · have := hsz v hv'
    rw [CStep.objSize_of_sizeOf hn] at this
    simpa using this

theorem defSlice {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us) {u : Nat}
    {P : Program} (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) : DefSliceAt fl vo P.enums d body := by
  obtain ⟨U, hU⟩ := lowerAt_unit hl hP
  obtain ⟨hsrc, ht, -⟩ := lowerAt_ok hU
  have hc : (Slice.checkAt fl P).isEmpty = true := (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1
  have htf : Typed.func Target.x86_64_linux P d body fl false vo = true := by
    have := Frontend.Typed.checkAt_funcs ht d hd; rw [hb] at this; exact this
  have h := defParams hl hP hd hb
  exact ⟨h.params, h.objs, h.names, h.nobool, Progress.func_funType htf (.inl (noSret_of_check hc d hd body hb)), h.pmap, h.noEnum⟩

/-- A definition of a unit that lowers whose result is returned in
memory is typed by `Typed.defRetMemOk` (`Typed.func`'s other arm,
`funTypeOk`, asks a result type of the slices). -/
theorem defRetMem {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us) {u : Nat}
    {P : Program} (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true) :
    Typed.defRetMemOk Target.x86_64_linux P d body fl vo = true := by
  obtain ⟨U, hU⟩ := lowerAt_unit hl hP
  obtain ⟨-, ht, -⟩ := lowerAt_ok hU
  have h : Typed.func Target.x86_64_linux P d body fl false vo = true := by
    have := Frontend.Typed.checkAt_funcs ht d hd; rw [hb] at this; exact this
  have hnf : ∀ fl', Typed.funTypeOk P.enums (Slice.namedType (Slice.defType d body)) fl' vo = false := fun fl' => by
    cases hf : Typed.funTypeOk P.enums (Slice.namedType (Slice.defType d body)) fl' vo
    · rfl
    · obtain ⟨c, hc⟩ := C.comp_of_retInMem hm
      have := (Progress.funType_noAbiAt hf).2 c
      rw [Frontend.Slice.namedType_ret, Frontend.Slice.defType_ret] at this
      exact absurd hc this
  cases fl <;> cases vo <;> simp only [Typed.func, hnf, Bool.false_or, Bool.and_eq_true] at h
  all_goals first | exact h.1.1.1.1.1.2.1 | exact h.1.1.1.1.1.1.2.1

/-- At either flag, no definition of a unit that lowers returns its
result in memory (`C.NoSret`, from `Slice.checkFunction`):
`Progress.UnitsAt.noSret`. -/
theorem noSretAt {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit}
    (hl : LowersAt fl vo R ps us) {P : Program} (hP : P ∈ ps) : C.NoSret P := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨U, hU⟩ := lowerAt_unit hl (List.getElem?_eq_getElem hu)
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  exact noSret_of_check (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1

/-- At the flag `fl`, the received types of the parameters of a
definition of a unit that lowers slice as the declared ones and, at
`true`, are of the declared ones' floating types (`Slice.checkFunction`):
`Progress.UnitsAt.incoming`. -/
theorem defIncomingFlAt {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us)
    {P : Program} (hP : P ∈ ps) {d : FunctionDecl} (hd : d ∈ P.functions.toList) {body : FunctionBody}
    (hb : d.body = some body) :
    ∀ p ∈ body.params.toList, Slice.QualType.slice? P.enums p.incoming = Slice.QualType.slice? P.enums p.var.type ∧
      (fl = true → Slice.QualType.flt? p.incoming = Slice.QualType.flt? p.var.type) := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨U, hU⟩ := lowerAt_unit hl (List.getElem?_eq_getElem hu)
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  have hc : (Slice.checkAt fl ps[u]).isEmpty = true := (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1
  intro q hq
  have := checkFunction_paramsAt hb (check_functionAt hc hd (by simp [hb])) q hq
  exact ⟨this.2.1, this.2.2⟩

/-- At the flag `fl`, the received types of the parameters of a
definition of a unit that lowers are the declared ones up to typedef
names and qualifiers (`Slice.checkFunction`'s passing check):
`Progress.UnitsAt.incomingTy`. -/
theorem defIncomingTyAt {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit}
    (hl : LowersAt fl vo R ps us)
    {P : Program} (hP : P ∈ ps) {d : FunctionDecl} (hd : d ∈ P.functions.toList) {body : FunctionBody}
    (hb : d.body = some body) : ∀ p ∈ body.params.toList, p.incoming.ty.erase = p.var.type.ty.erase := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨U, hU⟩ := lowerAt_unit hl (List.getElem?_eq_getElem hu)
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  have hc : (Slice.checkAt fl ps[u]).isEmpty = true := (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1
  exact checkFunction_paramsErase hb (check_functionAt hc hd (by simp [hb]))

/-- A definition of a unit that lowers, at either flag, and that is not
variadic (`hv`), is in the ABI relation's domain (`slice.abi`). A
variadic one is checked at its named-parameter type
(`Slice.namedType`), since `DefCovered` excludes every variadic type. -/
theorem defCovered {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us) {u : Nat}
    {P : Program} (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) (hv : d.type.variadic = false) :
    C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true := by
  obtain ⟨U, hU⟩ := lowerAt_unit hl hP
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  have h := check_coveredAt (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1 hd hb
  rwa [Frontend.Slice.namedType_of_not_variadic hv] at h

/-- The objects of a definition of a unit that lowers, at either flag,
have positive sizes (`Typed.func`). -/
theorem defObjsPos {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt fl vo R ps us) {u : Nat}
    {P : Program} (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) :
    ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList, ∀ n,
      C.objSize Target.x86_64_linux P.composites P.enums v.type.ty = some n → 0 < n := by
  obtain ⟨U, hU⟩ := lowerAt_unit hl hP
  obtain ⟨-, ht, -⟩ := lowerAt_ok hU
  have htf : Typed.func Target.x86_64_linux P d body fl false vo = true := by
    have := Frontend.Typed.checkAt_funcs ht d hd; rw [hb] at this; exact this
  obtain ⟨-, -, hsz, -, -⟩ := typedFunc_facts htf
  intro v hv n hn
  have := hsz v hv
  rw [hn] at this
  simpa using this

/-- The objects of an activation of a definition whose result is not
returned in memory are described by its lowering's slot declarations,
at either flag (`slotsOK_of_func` for both lowerings). -/
theorem func_slotsOK {d : FunctionDecl} {body : FunctionBody} {fl : Bool}
    (hf : func Target.x86_64_linux P.view d body fl = .ok fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false) :
    ∀ a : C.Act, a.body = body → SlotsOK Target.x86_64_linux P.composites P.enums
      (funcCtx Target.x86_64_linux P body).E.slotOf fn.slots a := by
  intro a ha
  refine ⟨fun x y s hx hy => ?_, fun x s lv hx hlv => ?_⟩
  · obtain ⟨_, hpx, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hx
    obtain ⟨_, hpy, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hy
    simp only [beq_iff_eq] at hpx hpy
    exact hpx.symm.trans hpy
  · have hlv' : (funcVars body).find? (·.name == x) = some lv := by
      unfold C.Act.localVar at hlv; rw [ha] at hlv; exact hlv
    have hv := find_findIdx hx hlv'
    obtain ⟨dd, hdd, hsz, hdal, hrl, hty⟩ := func_slotDecl hf hm hv
    exact ⟨dd, hdd, hsz, hdal, by rw [hrl, ha], hty⟩

/-- A floating type of the floats slice: its lowered type at `true`, its
access at its alignment (`Slice.fltAlign`), that `sizeOf` succeeds on
it, and the type itself. -/
theorem flt_facts {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    ∃ t, styOf? es Target.x86_64_linux q.ty true = some t ∧
      C.accessOf Target.x86_64_linux es q = some (Cfg.chunkOf t, Slice.fltAlign k) ∧
      (C.sizeOf Target.x86_64_linux es q.ty).isSome ∧ q.ty = .float k := by
  obtain ⟨ht, hk, -⟩ := Progress.flt?_inv h
  unfold C.accessOf
  rw [ht]
  rcases hk with rfl | rfl
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Unmarked ABI types. -/
theorem abiTys_unmarked (ts : List Sty) {fns : List Bool} (h : ∀ b ∈ fns, b = false) :
    abiTys ts fns = ts.map fun t => ⟨t, false⟩ := by
  have hg : ∀ i, fns.getD i false = false := by
    intro i
    cases hi : fns[i]? with
    | none => simp [List.getD_eq_getElem?_getD, hi]
    | some b => simp [List.getD_eq_getElem?_getD, hi, h b (List.mem_of_getElem? hi)]
  simp only [abiTys, hg]
  have := congrArg (List.map fun t => (⟨t, false⟩ : AbiTy)) (List.zipIdx_map_fst 0 ts)
  rw [List.map_map] at this
  exact this

/-- ABI types marked by the types' `isFnPtr` are `abiOfs`. -/
theorem abiTys_map_isFnPtr {cs : List CType} {ts : List Sty} (hl : cs.length = ts.length) :
    abiTys ts (cs.map isFnPtr) = abiOfs cs ts := by
  apply List.ext_getElem
  · simp [abiTys, abiOfs, hl]
  · intro i h1 h2
    have hi : i < cs.length := by simp [abiTys] at h1; omega
    simp [abiTys, abiOfs, abiOf, List.getD_eq_getElem?_getD, hi]

theorem abiOfs_unmarked : ∀ {cs : List CType} {ts : List Sty}, (∀ c ∈ cs, isFnPtr c = false) →
    cs.length = ts.length → abiOfs cs ts = ts.map fun t => ⟨t, false⟩
  | [], [], _, _ => rfl
  | c :: cs, t :: ts, h, hl => by
    simp only [abiOfs, List.zipWith_cons_cons, List.map_cons] at hl ⊢
    rw [show abiOf c t = ⟨t, false⟩ by simp [abiOf, h c (by simp)]]
    exact congrArg _ (abiOfs_unmarked (fun c' hc' => h c' (by simp [hc'])) (by simpa using hl))
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- **A definition and its lowering are `DefOKAt`**, at either flag. -/
theorem defOK {fl vo : Bool} {d : FunctionDecl} {body : FunctionBody} (hs : DefSliceAt fl vo P.enums d body)
    (hcov : d.type.variadic = false → C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true)
    (hf : func Target.x86_64_linux P.view d body fl = .ok fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    (hnv : ∀ p ∈ body.params.toList, C.TyNoVol P.composites p.var.type) :
    DefOKAt fl P d body fn := by
  have hlen := params_length hf hm
  refine ⟨?_, ⟨?_, ?_⟩, ?_, hcov, ?_, Frontend.Slice.defType_ret d body ▸ Frontend.Slice.namedType_ret _ ▸ (Progress.funType_noAbiAt hs.fnTy).2, hnv, func_resParam hf⟩
  · refine pw_of_index (by simp [hlen]) fun i c t hc ht => ?_
    rw [List.getElem?_map] at hc ht
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨t, ht', hsty⟩ := func_param hf hm hp
    rw [ht'] at hst; cases hst
    rcases hs.params p (List.mem_of_getElem? hp) with ⟨τ, hτ, hinc, -⟩ | ⟨rfl, k, hk, hinc, -⟩
    · rw [styOf?_sliceAtFl hτ] at hsty; cases hsty
      have hi := (incoming_sliceAt (fl := fl) (T := Target.x86_64_linux) hτ hinc).1
      exact ⟨hi, noAbiTy_of_styOfAt (fl := fl) hi⟩
    · obtain ⟨-, -, -, -, hvt⟩ := flt_facts (es := P.enums) hk
      obtain ⟨-, -, -, -, hit⟩ := flt_facts (es := P.enums) hinc
      have hsi : styOf? P.enums Target.x86_64_linux p.incoming.ty true = some t := by rw [hit, ← hvt]; exact hsty
      exact ⟨hsi, noAbiTy_of_styOfAt hsi⟩
  · refine pw_of_index hlen.symm fun i p st hp hst => ?_
    obtain ⟨t, hst', hsty⟩ := func_param hf hm hp
    rw [hst'] at hst; cases hst
    obtain ⟨dd, hdd, hsz, hdal, hrl, hty⟩ := func_slotDecl hf hm (funcVars_param hp)
    have hname := findIdx_name hs.names (funcVars_param hp)
    rcases hs.params p (List.mem_of_getElem? hp) with ⟨τ, hτ, hinc, hal⟩ | ⟨rfl, k, hk, hinc, hal⟩
    · rw [styOf?_sliceAtFl hτ] at hsty; cases hsty
      obtain ⟨t, qs, w, hq, hsh⟩ := sliceAt_shape hτ
      have hna : ∀ e n, p.var.type.ty ≠ .array e n := by
        intro e n he; rw [hq] at he; simp only [QualType.ty] at he
        rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> cases he
      have hnf : ∀ fk, p.var.type.ty.nonAtomic ≠ .float fk := by
        intro fk he; rw [hq] at he; simp only [QualType.ty] at he
        rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> simp [CType.nonAtomic] at he
      rw [CStep.localAlign_of_not_array hna] at hdal
      have hsz' : C.sizeOf Target.x86_64_linux P.enums p.var.type.ty = some dd.size := by
        have h1 := sliceAt_size_ty (es := P.enums) hτ
        rw [CStep.objSize_of_sizeOf h1] at hsz; rw [h1, hsz]
      refine ⟨hname, (incoming_sliceAt (fl := fl) hτ hinc).2.2, ⟨dd, hdd, hsz', hdal, ?_, ?_⟩,
        fun _ _ _ h => absurd h (hnf _)⟩
      · have hnb : τ ≠ .int .bool := by
          rintro rfl; have := hs.nobool p (List.mem_of_getElem? hp)
          cases vo <;> simp_all [Typed.qIsBool, Slice.QualType.sliceAt?]
        rw [hdal, hal]
        cases hfn : τ.isFnPtr
        · exact ⟨_, access_sliceAt hτ hnb hfn, .inl rfl⟩
        · -- A pointer to a function (fn-ptr F3b-i): C's `fnPtr` chunk.
          obtain ⟨h1, h2⟩ := access_sliceFnAt hτ hfn
          exact ⟨_, h1, .inr ⟨rfl, h2⟩⟩
      · exact hty
    · obtain ⟨t', hst'', hacc, hsom, hvt⟩ := flt_facts (es := P.enums) hk
      obtain ⟨-, -, -, -, hit⟩ := flt_facts (es := P.enums) hinc
      rw [hsty] at hst''; cases hst''
      rw [CStep.localAlign_of_not_array (fun e n he => by rw [hvt] at he; cases he)] at hdal
      have hsz' : C.sizeOf Target.x86_64_linux P.enums p.var.type.ty = some dd.size := by
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsom
        rw [CStep.objSize_of_sizeOf hn] at hsz; rw [hn, hsz]
      refine ⟨hname, fun _ => by rw [hit, hvt], ⟨dd, hdd, hsz', hdal, ?_, ?_⟩, fun fk₁ fk₂ h₁ h₂ => ?_⟩
      · rw [hacc, hdal, hal]; exact ⟨_, rfl, .inl rfl⟩
      · exact hty
      · rw [hit] at h₁; rw [hvt] at h₂; cases h₁; cases h₂; rfl
  · exact func_slotsOK hf hm
  · exact fun p hp => hs.objs p.var (List.mem_append_left _ (List.mem_map_of_mem hp))
  · -- The marks: a parameter's is its function type's, which is the
    -- one of the type the caller passes (fn-ptr F3b-i).
    show abiTys _ fn.sig.fnParams = _
    rw [sigOf?_fnParams (func_inv hf hm).2.1]
    have hm : fnMarks (Slice.defType d body).params = body.params.toList.map (fun p => isFnPtr p.incoming.ty) := by
      have hft := hs.fnTy
      have h1 : fnMarks (Slice.defType d body).params = ((Slice.defType d body).params.map (Slice.QualType.sliceAt? P.enums vo)).map
          (fun o => o.any Slice.Ty.isFnPtr) := by
        rw [fnMarks, List.map_map]
        refine List.map_congr_left fun q hq => ?_
        cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hft
        · exact isFnPtr_sliceFlt (.inl (hft.1.2 q hq))
        · exact isFnPtr_sliceFlt (hft.1.2 q hq)
      rw [h1, ← hs.pmap, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      rcases hs.params p hp with ⟨τ, hτ, hinc, -⟩ | ⟨-, k, hk, hinc, -⟩
      · simp only [Function.comp, hτ, Option.any_some]
        exact (incoming_sliceAt (fl := fl) (T := Target.x86_64_linux) hτ hinc).2.1.symm
      · have hn : Slice.QualType.sliceAt? P.enums vo p.var.type = none := by
          cases vo
          · exact flt?_slice hk
          · exact sliceV_float (flt?_ty hk)
        simp only [Function.comp, hn, Option.any_none]; rw [flt?_ty hinc]; rfl
    have := abiTys_map_isFnPtr (cs := body.params.toList.map (·.incoming.ty)) (ts := fn.params.map (·.2))
      (by simp [hlen])
    rw [List.map_map] at this
    rw [hm, Lc.Func.paramTys, func_resParam hf, resTys_none, List.nil_append]; exact this

/-! ### Definitions whose result is returned in memory -/

/-- The lowered parameters after the result slot, of a lowering by
`funcMem`. -/
theorem funcMem_params (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.enums T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params.tail := by
  rw [func_eq_mem hm] at h
  obtain ⟨_, params, _, _, _, _, hp, _, _, _, _, _, _, _, hps, _⟩ := funcMem_inv h
  rw [hps]; exact hp

theorem paramsMem_length (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    fn.params.tail.length = body.params.toList.length := by
  simpa using (pw_length (forall₂_of_mapM (funcMem_params h hm))).symm

/-- The lowered parameter `i` after the result slot. -/
theorem func_paramMem (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) {i : Nat}
    {p : Param} (hp : body.params.toList[i]? = some p) :
    ∃ t, fn.params.tail[i]? = some (i, t) ∧ styOf? P.enums T p.var.type.ty fl = some t := by
  obtain ⟨st, hst⟩ := some_of_length (paramsMem_length h hm).symm hp
  have := pw_index (forall₂_of_mapM (funcMem_params h hm)) (zipIdx_some hp) hst
  dsimp only at this
  obtain ⟨t, ht, he⟩ := bind_ok this
  cases he
  exact ⟨t, hst, liftOpt_ok ht⟩

/-- The result slot is declared, after the objects' slots. -/
theorem funcMem_slotDecl_res (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true)
    {rs : SlotDecl} (hrs : Lower.resSlot T P.enums f (funcVars body).length = .ok rs) : slotDecl fn.slots rs.id = some rs := by
  obtain ⟨rs', hrs', hl, hget, hid, -⟩ := funcMem_resSlot h hm
  rw [hrs] at hrs'; cases hrs'
  unfold slotDecl
  rw [List.find?_eq_some_iff_getElem]
  have hi : (funcVars body).length < fn.slots.length := by omega
  refine ⟨by simp, (funcVars body).length, hi, (List.getElem?_eq_some_iff.1 hget).2, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, (funcVars body)[j]? = some v := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨d, hd, -, hdid, -⟩ := func_slot h hv
  rw [List.getElem?_eq_getElem (by omega)] at hd; cases hd
  simp only [hdid, hid]
  simp only [Bool.not_eq_true']
  exact beq_false_of_ne (Nat.ne_of_lt hj)

/-- **A definition whose result is returned in memory and its lowering
are `DefMemOKAt`**, at either flag. -/
theorem defOK_mem {fl vo : Bool} {d : FunctionDecl} {body : FunctionBody} (hs : DefParamsAt fl vo P.enums d body)
    (hdm : Typed.defRetMemOk Target.x86_64_linux P d body fl vo = true)
    (hcov : C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true)
    (hf : func Target.x86_64_linux P.view d body fl = .ok fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true)
    (hnv : ∀ p ∈ body.params.toList, C.TyNoVol P.composites p.var.type) :
    DefMemOKAt fl P d body fn := by
  have hlen := paramsMem_length hf hm
  have hf' := hf
  rw [func_eq_mem hm] at hf'
  obtain ⟨_, params, sig, rs, _, _, _, hsig, hvar, hrs, _, hsg, _, _, hps, _⟩ := funcMem_inv hf'
  obtain ⟨rs', bd, hrs', hbd, nS, hS⟩ := funcMem_body hf hm
  rw [hrs] at hrs'; cases hrs'
  obtain ⟨rs'', hrs'', -, -, hid, hps'⟩ := funcMem_resSlot hf hm
  rw [hrs] at hrs''; cases hrs''
  have hpe : Pw (ParamOK Target.x86_64_linux P.composites P.enums (funcCtx Target.x86_64_linux P body).E.slotOf fn.slots)
      body.params.toList fn.params.tail := by
    refine pw_of_index hlen.symm fun i p st hp hst => ?_
    obtain ⟨t, hst', hsty⟩ := func_paramMem hf hm hp
    rw [hst'] at hst; cases hst
    obtain ⟨dd, hdd, hsz, hdal, hrl, hty⟩ := func_slotDecl_any hf (funcVars_param hp)
    have hname := findIdx_name hs.names (funcVars_param hp)
    rcases hs.params p (List.mem_of_getElem? hp) with ⟨τ, hτ, hinc, hal⟩ | ⟨rfl, k, hk, hinc, hal⟩
    · rw [styOf?_sliceAtFl hτ] at hsty; cases hsty
      obtain ⟨t, qs, w, hq, hsh⟩ := sliceAt_shape hτ
      have hna : ∀ e n, p.var.type.ty ≠ .array e n := by
        intro e n he; rw [hq] at he; simp only [QualType.ty] at he
        rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> cases he
      have hnf : ∀ fk, p.var.type.ty.nonAtomic ≠ .float fk := by
        intro fk he; rw [hq] at he; simp only [QualType.ty] at he
        rcases hsh with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> simp [CType.nonAtomic] at he
      rw [CStep.localAlign_of_not_array hna] at hdal
      have hsz' : C.sizeOf Target.x86_64_linux P.enums p.var.type.ty = some dd.size := by
        have h1 := sliceAt_size_ty (es := P.enums) hτ
        rw [CStep.objSize_of_sizeOf h1] at hsz; rw [h1, hsz]
      refine ⟨hname, (incoming_sliceAt (fl := fl) hτ hinc).2.2, ⟨dd, hdd, hsz', hdal, ?_, ?_⟩,
        fun _ _ _ h => absurd h (hnf _)⟩
      · have hnb : τ ≠ .int .bool := by
          rintro rfl; have := hs.nobool p (List.mem_of_getElem? hp)
          cases vo <;> simp only [Typed.qIsBool, Slice.QualType.sliceAt?] at this hτ <;> simp [hτ] at this
        rw [hdal, hal]
        cases hfn : τ.isFnPtr
        · exact ⟨_, access_sliceAt hτ hnb hfn, .inl rfl⟩
        · obtain ⟨h1, h2⟩ := access_sliceFnAt hτ hfn
          exact ⟨_, h1, .inr ⟨rfl, h2⟩⟩
      · exact hty
    · obtain ⟨t', hst'', hacc, hsom, hvt⟩ := flt_facts (es := P.enums) hk
      obtain ⟨-, -, -, -, hit⟩ := flt_facts (es := P.enums) hinc
      rw [hsty] at hst''; cases hst''
      rw [CStep.localAlign_of_not_array (fun e n he => by rw [hvt] at he; cases he)] at hdal
      have hsz' : C.sizeOf Target.x86_64_linux P.enums p.var.type.ty = some dd.size := by
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsom
        rw [CStep.objSize_of_sizeOf hn] at hsz; rw [hn, hsz]
      refine ⟨hname, fun _ => by rw [hit, hvt], ⟨dd, hdd, hsz', hdal, ?_, ?_⟩, fun fk₁ fk₂ h₁ h₂ => ?_⟩
      · rw [hacc, hdal, hal]; exact ⟨_, rfl, .inl rfl⟩
      · exact hty
      · rw [hit] at h₁; rw [hvt] at h₂; cases h₁; cases h₂; rfl
  have hne : ∀ x s, (funcCtx Target.x86_64_linux P body).E.slotOf x = some s → s ≠ rs.id := by
    intro x s hx
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hx
    rw [hid]; exact Nat.ne_of_lt hlt
  refine ⟨?_, ⟨hpe, fun a ha => slotsOK_of_func hf ha,
    ⟨rs, hrs, hps', funcMem_slotDecl_res hf hm hrs, hne, bd, hbd, nS, hS⟩⟩,
    fun p hp => hs.objs p.var (List.mem_append_left _ (List.mem_map_of_mem hp)), hcov, hvar, ?_, hnv⟩
  · refine pw_of_index (by rw [List.length_map, List.length_map, hlen]) fun i c t hc ht => ?_
    rw [List.getElem?_map] at hc ht
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨t, ht', hsty⟩ := func_paramMem hf hm hp
    rw [ht'] at hst; cases hst
    rcases hs.params p (List.mem_of_getElem? hp) with ⟨τ, hτ, hinc, -⟩ | ⟨rfl, k, hk, hinc, -⟩
    · rw [styOf?_sliceAtFl hτ] at hsty; cases hsty
      have hi := (incoming_sliceAt (fl := fl) (T := Target.x86_64_linux) hτ hinc).1
      exact ⟨hi, noAbiTy_of_styOfAt (fl := fl) hi⟩
    · obtain ⟨-, -, -, -, hvt⟩ := flt_facts (es := P.enums) hk
      obtain ⟨-, -, -, -, hit⟩ := flt_facts (es := P.enums) hinc
      have hsi : styOf? P.enums Target.x86_64_linux p.incoming.ty true = some t := by rw [hit, ← hvt]; exact hsty
      exact ⟨hsi, noAbiTy_of_styOfAt hsi⟩
  · -- The marks: the result object's address is no pointer to a
    -- function; a parameter's is its function type's, which is the one
    -- of the type the caller passes (fn-ptr F3b-i).
    show abiTys _ fn.sig.fnParams = _
    have hE : (entryType Target.x86_64_linux P.view d body).params = C.resSlotTy d :: (Slice.defType d body).params := by
      unfold entryType; rw [Program.view_composites, Program.view_enums, if_pos hm]; split; rename_i hd; rw [hd]; rfl
    rw [hsg, sigOf?_fnParams hsig, hE]
    have hmk : fnMarks (Slice.defType d body).params = body.params.toList.map (fun p => isFnPtr p.incoming.ty) := by
      have h1 : fnMarks (Slice.defType d body).params = ((Slice.defType d body).params.map (Slice.QualType.sliceAt? P.enums vo)).map
          (fun o => o.any Slice.Ty.isFnPtr) := by
        rw [fnMarks, List.map_map]
        refine List.map_congr_left fun q hq => ?_
        cases fl <;> simp only [Typed.defRetMemOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hdm
        · exact isFnPtr_sliceFlt (.inl (hdm.2 q hq))
        · exact isFnPtr_sliceFlt (hdm.2 q hq)
      rw [h1, ← hs.pmap, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      rcases hs.params p hp with ⟨τ, hτ, hinc, -⟩ | ⟨-, k, hk, hinc, -⟩
      · simp only [Function.comp, hτ, Option.any_some]
        exact (incoming_sliceAt (fl := fl) (T := Target.x86_64_linux) hτ hinc).2.1.symm
      · have hn : Slice.QualType.sliceAt? P.enums vo p.var.type = none := by
          cases vo
          · exact flt?_slice hk
          · exact sliceV_float (flt?_ty hk)
        simp only [Function.comp, hn, Option.any_none]; rw [flt?_ty hinc]; rfl
    have hisf : isFnPtr (C.resSlotTy d).ty = false := by
      obtain ⟨c, hc⟩ := C.comp_of_retInMem hm
      show isFnPtr (.pointer d.type.ret) = false
      generalize d.type.ret = r at hc ⊢
      obtain ⟨t, q, w⟩ := r
      simp only [QualType.ty] at hc; subst hc; rfl
    have hfm : fnMarks (C.resSlotTy d :: (Slice.defType d body).params) =
        ((C.resSlotTy d).ty :: body.params.toList.map (·.incoming.ty)).map isFnPtr := by
      show isFnPtr (C.resSlotTy d).ty :: fnMarks _ = _
      rw [hmk, List.map_cons, List.map_map]; rfl
    rw [Lc.Func.paramTys, func_resParam hf, resTys_none, List.nil_append]
    rw [hfm, hps, abiTys_map_isFnPtr (by rw [hps] at hlen; simpa using hlen.symm)]
    simp only [List.map_cons, List.tail_cons]
    show abiOf (C.resSlotTy d).ty .ptr :: _ = _
    rw [show abiOf (C.resSlotTy d).ty .ptr = ⟨.ptr, false⟩ from by simp [abiOf, hisf]]
    rfl

end SF

open SF in
/-- **The facts of the first slice, of units that lower**, at either
flag. -/
theorem sliceFacts_setting {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
    (hl : LowersAt fl vo (Profiles.retained ps) ps us) : DefsOKAt fl ps ∧ RetsOKAt fl ps ∧ ObjsPos ps := by
  refine ⟨fun u sym P d body fn hP hd hf => ?_, retsOKAt fl ps, fun u sym d body hd => ?_⟩
  · obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
    have hV := objsNoVol_of_lower hl u sym d body hd
    rw [CStep.comps_of_unit hP] at hV
    have hnv : ∀ p ∈ body.params.toList, C.TyNoVol P.composites p.var.type :=
      fun p hp => hV p.var (List.mem_append_left _ (List.mem_map_of_mem hp))
    refine ⟨fun hm => defOK (defSlice hl hP hmem hb) (defCovered hl hP hmem hb) hf hm hnv, fun hm => ?_⟩
    -- A result returned in memory (`Lower.funcMem`), not variadic.
    have hdm := defRetMem hl hP hmem hb hm
    have hvar : d.type.variadic = false := by
      cases fl <;> simp only [Typed.defRetMemOk, Bool.and_eq_true, Bool.not_eq_true'] at hdm <;> exact hdm.1.2
    exact defOK_mem (defParams hl hP hmem hb) hdm (defCovered hl hP hmem hb hvar) hf hm hnv
  · obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
    obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
    rw [CStep.comps_of_unit hP, CStep.enums_of_unit hP]
    exact defObjsPos hl hP hmem hb

/-! ### The startup memory -/

theorem unitsOf_mem {L : C.Linked} {s : C.Sym} {u : Nat} {P : Program} (h : (u, P) ∈ L.unitsOf s) : P ∈ L.units := by
  unfold C.Linked.unitsOf at h
  split at h
  · split at h
    · rename_i hP
      rw [List.mem_singleton] at h; cases h
      exact List.mem_of_getElem? hP
    · cases h
  · obtain ⟨⟨P', u'⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact fst_mem_of_mem_zipIdx hm

/-- A unit of a symbol's units is the link's unit at its index. -/
theorem unitsOf_get {L : C.Linked} {s : C.Sym} {u : Nat} {P : Program} (h : (u, P) ∈ L.unitsOf s) :
    L.units[u]? = some P := by
  unfold C.Linked.unitsOf at h
  split at h
  · split at h
    · rename_i hP
      rw [List.mem_singleton] at h; cases h
      exact hP
    · cases h
  · obtain ⟨⟨P', u'⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact List.mem_zipIdx_iff_getElem?.1 hm

theorem objDef_pos {fl vo : Bool} {ps : List Program} [Profiles ps]
    (ht : ∀ p ∈ ps, Frontend.Typed.checkAt fl p false vo = true ∧ Proof.Progress.Scoped p) {s : C.Sym}
    {u : Nat} {g : GlobalVar} (hd : (u, g) ∈ (srcL ps).objDefs s) {n : Nat}
    (hn : C.objSize Target.x86_64_linux ((srcL ps).comps u) ((srcL ps).enums u) g.type.ty = some n) : 0 < n := by
  unfold C.Linked.objDefs at hd
  obtain ⟨hd, hdef⟩ := List.mem_filter.1 (C.mem_keepFirstCommon hd)
  unfold C.Linked.objDecls at hd
  obtain ⟨⟨u', P⟩, hu, hg⟩ := List.mem_flatMap.1 hd
  obtain ⟨g', hg', he⟩ := List.mem_map.1 hg
  cases he
  have hP : P ∈ ps := unitsOf_mem hu
  rw [CStep.comps_of_unit (unitsOf_get hu), CStep.enums_of_unit (unitsOf_get hu)] at hn
  have h := (ht P hP).1
  obtain ⟨sz, hsz, hpos⟩ := option_any (Frontend.Typed.checkAt_globalSize h g (List.mem_filter.1 hg').1 (by simp [hdef]))
  rw [hn] at hsz; cases hsz
  exact of_decide_eq_true hpos

/-- **The objects of a startup memory have positive sizes**, for units
that lower at either flag: the units' (`TypedAt fl`), the environment's external objects and its own static
storage (`InitMem`, C17 6.2.6.1p2). -/
theorem objPos_init {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {m₀ : C.Mem}
    (hl : LowersAt fl vo (Profiles.retained ps) ps us) (ht : ∀ p ∈ ps, Frontend.Typed.checkAt fl p false vo = true ∧ Proof.Progress.Scoped p)
    (hm : C.InitMem (srcL ps) m₀) : CStep.ObjPos m₀ := by
  intro b blk hb _ hob
  by_cases hs : b < (srcL ps).syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    cases hib with
    | fnUnit _ hk => simp [C.Block.isObject, hk] at hob
    | fnEnv _ _ hk => simp [C.Block.isObject, hk] at hob
    | objUnit hd hsz _ hsize => rw [hsize]; exact objDef_pos ht (by rw [hd]; exact List.mem_singleton_self _) hsz
    | objEnv _ _ _ _ _ _ _ hpos _ => exact hpos
  · by_cases hss : b < (srcL ps).syms.length + (srcL ps).strs.length
    · -- A string literal's block: its code units, at least one, each 1, 2 or
      -- 4 bytes wide (`Slice.strOk`).
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have hlt : i < (srcL ps).strs.length := Nat.lt_of_add_lt_add_left hss
      obtain ⟨blk', hb', hsb, -⟩ := hm.strs i _ (List.getElem?_eq_getElem hlt)
      rw [hb] at hb'; cases hb'
      rw [hsb.size]
      obtain ⟨⟨P, u⟩, hu, hx⟩ := List.mem_flatMap.1 (List.getElem_mem hlt : (srcL ps).strs[i] ∈ _)
      obtain ⟨d, hd, hdx⟩ := List.mem_map.1 hx
      rw [← hdx]
      have hP := List.mk_mem_zipIdx_iff_getElem?.1 hu
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
      have hk := Frontend.Slice.strOk_of_stringsOk (lowerAt_all_strings hl P
        (List.mem_of_getElem? (by simpa [srcL] using hP))) hj
      simp only [Frontend.Slice.strOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hk
      simp only [C.unitSize]
      apply Nat.mul_pos (Nat.pos_of_ne_zero hk.1.1.2)
      rcases hk.1.2 with (h | h) | h <;> omega
    by_cases hn : b < m₀.next
    · obtain ⟨blk', hb', hst⟩ := hm.envStatic b (Nat.le_of_not_lt hss) hn
      rw [hb] at hb'; cases hb'
      exact hst.2.2.2.2.2.1
    · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

end VerifiedCC.Proof.Lower
