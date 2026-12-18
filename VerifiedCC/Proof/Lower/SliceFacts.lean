/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Assemble
import VerifiedCC.Proof.Lower.SliceFactsCheck

/-!
# The facts of the first slice

`SliceFacts.setting` (`Assemble.lean`): units that lower have the facts
of the first slice the step lemmas take:

* `DefsOK`: every definition is not variadic (`Slice.checkFunType`),
  its parameters' ABI types (as the caller passes them) lower to the
  lowered parameters' types and are no function pointers, its
  parameters are bound as the lowering binds them (`ParamOK`: the slot of
  the name, by the distinct names of `Typed.func`; the type passed of
  the declared type's slice type, `Slice.checkFunction`; the natural
  alignment, `Slice.checkAlign`), its objects are described by the
  slot declarations (`SlotsOK`), and its parameters have positive sizes;
* `RetsOK`: a lowered function returns no function pointer
  (`Lower.func` rejects one, `retFnPtr`);
* `ObjsPos`: every definition's parameters and locals are objects of
  the slice (`Slice.checkLocal`), of positive sizes (`object_size`);
* `SliceFacts.init` (`objPos_init`): the startup memory's objects have
  positive sizes: the units' (`Typed`), the environment's (`InitMem`).

`sliceFacts` is the full `SliceFacts`.

The facts of a definition come from `Slice.check` (which `lower`
decides, `SliceFactsCheck.lean`), `Typed` (which `lower` checks), and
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

theorem slots_length (h : func T P f body fl = .ok fn) : fn.slots.length = (funcVars body).length := by
  obtain ⟨-, -, hs, -, -⟩ := func_inv h
  simpa using (pw_length (forall₂_of_mapM hs)).symm

theorem params_length (h : func T P f body fl = .ok fn) : fn.params.length = body.params.toList.length := by
  obtain ⟨-, -, -, hp, -⟩ := func_inv h
  simpa using (pw_length (forall₂_of_mapM hp)).symm

/-- The slot declaration of object `i` of the function. -/
theorem func_slot (h : func T P f body fl = .ok fn) {i : Nat} {v : LocalVar} (hv : (funcVars body)[i]? = some v) :
    ∃ d, fn.slots[i]? = some d ∧ C.objSize T P.composites v.type.ty = some d.size ∧ d.id = i ∧
      d.align = C.localAlign T P.composites v ∧
      d.writable = !C.constObj v.type ∧ d.volatile = C.volRanges T P.composites d.size v.type ∧
      d.regLike = C.regLikeIn body v := by
  obtain ⟨-, -, hs, -, -⟩ := func_inv h
  obtain ⟨d, hd⟩ := some_of_length (slots_length h).symm hv
  have := pw_index (forall₂_of_mapM hs) (zipIdx_some hv) hd
  dsimp only at this
  obtain ⟨size, hsz, he⟩ := bind_ok this
  cases he
  exact ⟨_, hd, liftOpt_ok hsz, rfl, rfl, rfl, rfl, rfl⟩

/-- The lowered parameter `i`. -/
theorem func_param (h : func T P f body fl = .ok fn) {i : Nat} {p : Param} (hp : body.params.toList[i]? = some p) :
    ∃ t, fn.params[i]? = some (i, t) ∧ styOf? T p.var.type.ty fl = some t := by
  obtain ⟨-, -, -, hps, -⟩ := func_inv h
  obtain ⟨st, hst⟩ := some_of_length (params_length h).symm hp
  have := pw_index (forall₂_of_mapM hps) (zipIdx_some hp) hst
  dsimp only at this
  obtain ⟨t, ht, he⟩ := bind_ok this
  cases he
  exact ⟨t, hst, liftOpt_ok ht⟩

/-- The slot declaration of slot `i`. -/
theorem func_slotDecl (h : func T P f body fl = .ok fn) {i : Nat} {v : LocalVar} (hv : (funcVars body)[i]? = some v) :
    ∃ d, slotDecl fn.slots i = some d ∧ C.objSize T P.composites v.type.ty = some d.size ∧
      d.align = C.localAlign T P.composites v ∧
      d.writable = !C.constObj v.type ∧ d.volatile = C.volRanges T P.composites d.size v.type ∧
      d.regLike = C.regLikeIn body v := by
  obtain ⟨d, hd, hsz, -, hal, hw, hvol, hrl⟩ := func_slot h hv
  have hids : ∀ j e, fn.slots[j]? = some e → e.id = 0 + j := fun j e he => by
    obtain ⟨v', hv'⟩ := some_of_length (slots_length h) he
    obtain ⟨e', he', -, hid, -, -, -, -⟩ := func_slot h hv'
    rw [he] at he'; cases he'; rw [hid, Nat.zero_add]
  refine ⟨d, ?_, hsz, hal, hw, hvol, hrl⟩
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
theorem entryVal_slice {a b : QualType} {τ : Ty} (ha : Slice.QualType.slice? a = some τ)
    (hb : Slice.QualType.slice? b = some τ) : C.entryVal T a.ty b.ty = C.entryVal T a.ty a.ty := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty ha
  obtain ⟨t', qs', w', rfl, -, ht'⟩ := slice_ty hb
  rcases ctype_slice ht with ⟨k, -, rfl, rfl⟩ | ⟨q, τ', rfl, rfl⟩
  · rcases ctype_slice ht' with ⟨k', -, rfl, h⟩ | ⟨q', τ'', rfl, h⟩
    · cases h; rfl
    · cases h
  · rcases ctype_slice ht' with ⟨_, -, rfl, h⟩ | ⟨q', τ'', rfl, -⟩
    · cases h
    · funext v; cases v <;> rfl

open Frontend.Slice (Ty) in
theorem access_slice {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ) (hnb : τ ≠ .int .bool) :
    C.accessOf Target.x86_64_linux q = some (Cfg.chunkOf (sty τ), τ.size) := by
  have hn := retFnPtr_slice h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨k, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · cases k <;> first | exact absurd rfl hnb | rfl | simp [Slice.intKindOk] at hk
  · obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> first | rfl | simp [retFnPtr, QualType.ty] at hn

/-! ### The facts of a definition -/

/-- What `Slice.check` and `Typed` say of a definition of a unit that
lowers. -/
structure DefSlice (d : FunctionDecl) (body : FunctionBody) : Prop where
  variadic : d.type.variadic = false
  params : ∀ p ∈ body.params.toList, ∃ τ, Slice.QualType.slice? p.var.type = some τ ∧
    Slice.QualType.slice? p.incoming = some τ ∧ p.var.align = τ.size
  objs : ∀ v ∈ funcVars body, ∀ n, C.sizeOf Target.x86_64_linux v.type.ty = some n → 0 < n
  names : ((funcVars body).map (·.name)).Nodup
  /-- No parameter is a `_Bool` (`Typed.func`). -/
  nobool : ∀ p ∈ body.params.toList, Typed.qIsBool p.var.type = false

theorem local_pos {fn : String} {v : LocalVar} (h : (Slice.checkLocal fn v).rejections.isEmpty = true) :
    ∀ n, C.sizeOf Target.x86_64_linux v.type.ty = some n → 0 < n := by
  rcases check_local h with ⟨t, k, ho, -⟩ | ⟨-, c, k, hc⟩
  rotate_left
  · intro n hn; rw [SliceCheck.compObject_sizeOf hc] at hn; cases hn
  obtain ⟨hk, hs⟩ := object_size ho
  intro n hn
  rw [hs] at hn; cases hn
  exact Nat.mul_pos hk (ty_size_pos t)

theorem defSlice {ps : List Program} {us : List Lc.Unit} (hl : ps.mapM lower = .ok us) {u : Nat} {P : Program}
    (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) : DefSlice d body := by
  obtain ⟨U, hU⟩ : ∃ U, lower P = .ok U := by
    rcases pw_getElem? (forall₂_of_mapM hl) u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
    · rw [h1] at hP; cases hP
    · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩
  obtain ⟨hsrc, ht, -⟩ := lower_ok hU
  have hc : (Slice.check P).isEmpty = true := (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1
  obtain ⟨hv, hps, hls⟩ := checkFunction_facts hb (check_function hc hd (by simp [hb]))
  have htf : Typed.func Target.x86_64_linux P d body = true := by
    have := ht.funcs d hd; rw [hb] at this; exact this
  simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnb, hnames⟩, -⟩, hpsl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := htf
  refine ⟨hv, fun p hp => ?_, fun v hv' => ?_, hnames, fun p hp => by simpa using hnb p hp⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hpsl p hp)
    obtain ⟨hloc, hinc⟩ := hps p hp
    rcases check_local hloc with ⟨t, k, ho, hal⟩ | ⟨ho, -⟩
    rotate_left
    · rw [object_of_slice hτ] at ho; cases ho
    rw [object_of_slice hτ] at ho; cases ho
    refine ⟨τ, hτ, hinc.trans hτ, ?_⟩
    rcases hal with h | ⟨⟨h, -⟩, -⟩
    · exact h
    · omega
  · rcases List.mem_append.1 hv' with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact local_pos (hps p hp).1
    · exact local_pos (hls v h)

/-- At either flag, the received types of the parameters of a
definition of a unit that lowers slice as the declared ones
(`Slice.checkFunction`). -/
theorem defIncomingAt {fl : Bool} {ps : List Program} {us : List Lc.Unit} (hl : ps.mapM (lowerAt fl) = .ok us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody}
    (hd : d ∈ P.functions.toList) (hb : d.body = some body) :
    ∀ p ∈ body.params.toList, Slice.QualType.slice? p.incoming = Slice.QualType.slice? p.var.type := by
  obtain ⟨U, hU⟩ : ∃ U, lowerAt fl P = .ok U := by
    rcases pw_getElem? (forall₂_of_mapM hl) u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
    · rw [h1] at hP; cases hP
    · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  have hc : (Slice.checkAt fl P).isEmpty = true := (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1
  exact checkFunction_incoming hb (check_functionAt hc hd (by simp [hb]))

/-- A definition of a unit that lowers is in the ABI relation's domain
(`slice.abi`). -/
theorem defCovered {ps : List Program} {us : List Lc.Unit} (hl : ps.mapM lower = .ok us) {u : Nat} {P : Program}
    (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) : C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true := by
  obtain ⟨U, hU⟩ : ∃ U, lower P = .ok U := by
    rcases pw_getElem? (forall₂_of_mapM hl) u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
    · rw [h1] at hP; cases hP
    · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩
  obtain ⟨hsrc, -, -⟩ := lower_ok hU
  exact check_covered (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1 hd hb

/-- The objects of a definition of a unit that lowers have positive
sizes (`Typed.func`). -/
theorem defObjsPos {ps : List Program} {us : List Lc.Unit} (hl : ps.mapM lower = .ok us) {u : Nat} {P : Program}
    (hP : ps[u]? = some P) {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList)
    (hb : d.body = some body) :
    ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList, ∀ n,
      C.objSize Target.x86_64_linux P.composites v.type.ty = some n → 0 < n := by
  obtain ⟨U, hU⟩ : ∃ U, lower P = .ok U := by
    rcases pw_getElem? (forall₂_of_mapM hl) u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
    · rw [h1] at hP; cases hP
    · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩
  obtain ⟨-, ht, -⟩ := lower_ok hU
  have htf : Typed.func Target.x86_64_linux P d body = true := by
    have := ht.funcs d hd; rw [hb] at this; exact this
  simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsz⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := htf
  intro v hv n hn
  have := (hsz v hv).2.2
  rw [hn] at this
  simpa using this

/-- The objects of an activation of a definition are described by its
lowering's slot declarations, at either flag. -/
theorem func_slotsOK {d : FunctionDecl} {body : FunctionBody} {fl : Bool}
    (hf : func Target.x86_64_linux P d body fl = .ok fn) :
    ∀ a : C.Act, a.body = body → SlotsOK Target.x86_64_linux P.composites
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
    obtain ⟨dd, hdd, hsz, hdal, hw, hvol, hrl⟩ := func_slotDecl hf hv
    exact ⟨dd, hdd, hsz, hdal, by rw [hw]; rfl, hvol.symm, by rw [hrl, ha]⟩

/-- **A definition and its lowering are `DefOK`.** -/
theorem defOK {d : FunctionDecl} {body : FunctionBody} (hs : DefSlice d body)
    (hcov : C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true)
    (hf : func Target.x86_64_linux P d body = .ok fn) : DefOK P d body fn := by
  have hlen := params_length hf
  have hpar : ∀ (i : Nat) (p : Param), body.params.toList[i]? = some p → ∃ τ t, fn.params[i]? = some (i, t) ∧
      Slice.QualType.slice? p.var.type = some τ ∧ Slice.QualType.slice? p.incoming = some τ ∧
      p.var.align = τ.size ∧ t = sty τ := by
    intro i p hp
    obtain ⟨τ, hτ, hinc, hal⟩ := hs.params p (List.mem_of_getElem? hp)
    obtain ⟨t, ht, hst⟩ := func_param hf hp
    rw [styOf?_slice hτ] at hst; cases hst
    exact ⟨τ, _, ht, hτ, hinc, hal, rfl⟩
  refine ⟨hs.variadic, ?_, ⟨?_, ?_⟩, ?_, hcov⟩
  · refine pw_of_index (by simp [hlen]) fun i c t hc ht => ?_
    rw [List.getElem?_map] at hc ht
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨τ, t, hst', -, hinc, -, rfl⟩ := hpar i p hp
    rw [hst'] at hst; cases hst
    exact ⟨styOf?_slice hinc, noFn_of_retFnPtr (retFnPtr_slice hinc), noAbiTy_of_styOf (styOf?_slice hinc)⟩
  · refine pw_of_index hlen.symm fun i p st hp hst => ?_
    obtain ⟨τ, t, hst', hτ, hinc, hal, rfl⟩ := hpar i p hp
    rw [hst'] at hst; cases hst
    obtain ⟨dd, hdd, hsz, hdal, hw, hvol, hrl⟩ := func_slotDecl hf (funcVars_param hp)
    have hna : ∀ (q : QualType) τ, Slice.QualType.slice? q = some τ → ∀ e n, q.ty ≠ .array e n := by
      rintro ⟨t, q, w⟩ τ h e n he
      simp only [QualType.ty] at he; subst he
      simp [Slice.QualType.slice?, Slice.CType.slice?] at h
    rw [CStep.localAlign_of_not_array (hna _ _ hτ)] at hdal
    have hsz' : C.sizeOf Target.x86_64_linux p.var.type.ty = some dd.size := by
      have h1 := SliceCheck.slice_size hτ
      rw [CStep.objSize_of_sizeOf h1] at hsz; rw [h1, hsz]
    refine ⟨?_, entryVal_slice hinc hτ, ⟨dd, hdd, hsz', hdal, ?_, ?_⟩,
      fun _ _ _ h => absurd h (Progress.slice_notFltKind (by rw [hτ]; rfl) _)⟩
    · exact findIdx_name hs.names (funcVars_param hp)
    · have hnb : τ ≠ .int .bool := by
        rintro rfl; have := hs.nobool p (List.mem_of_getElem? hp); simp [Typed.qIsBool, hτ] at this
      rw [access_slice hτ hnb, hdal, hal]
    · exact ⟨by rw [hw]; rfl, hvol.symm⟩
  · exact func_slotsOK hf
  · exact fun p hp => hs.objs p.var (List.mem_append_left _ (List.mem_map_of_mem hp))

end SF

open SF in
/-- **The facts of the first slice, of units that lower.** -/
theorem sliceFacts_setting {ps : List Program} [Profiles ps] {us : List Lc.Unit} (hl : ps.mapM lower = .ok us) :
    DefsOK ps ∧ RetsOK ps ∧ ObjsPos ps := by
  refine ⟨fun u sym P d body fn hP hd hf => ?_, retsOKAt false ps, fun u sym d body hd => ?_⟩
  · obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
    exact defOK (defSlice hl hP hmem hb) (defCovered hl hP hmem hb) hf
  · obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
    obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
    rw [CStep.comps_of_unit hP]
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

/-- A global object a unit defines has a positive size (`Typed`). -/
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

/-- `Typed.globalSize` at the flag. -/
theorem typedAt_globalSize {fl : Bool} {p : Program} (h : Frontend.TypedAt fl p) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      (C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·) = true := by
  simp only [Frontend.TypedAt, Typed.checkAt, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact fun g hg hk => h.1.1.2 g ⟨hg, hk⟩

theorem objDef_pos {fl : Bool} {ps : List Program} [Profiles ps]
    (ht : ∀ p ∈ ps, Frontend.TypedAt fl p ∧ Proof.Progress.Scoped p) {s : C.Sym}
    {u : Nat} {g : GlobalVar} (hd : (u, g) ∈ (srcL ps).objDefs s) {n : Nat}
    (hn : C.objSize Target.x86_64_linux ((srcL ps).comps u) g.type.ty = some n) : 0 < n := by
  unfold C.Linked.objDefs at hd
  obtain ⟨hd, hdef⟩ := List.mem_filter.1 hd
  unfold C.Linked.objDecls at hd
  obtain ⟨⟨u', P⟩, hu, hg⟩ := List.mem_flatMap.1 hd
  obtain ⟨g', hg', he⟩ := List.mem_map.1 hg
  cases he
  have hP : P ∈ ps := unitsOf_mem hu
  rw [CStep.comps_of_unit (unitsOf_get hu)] at hn
  have h := (ht P hP).1
  obtain ⟨sz, hsz, hpos⟩ := option_any (typedAt_globalSize h g (List.mem_filter.1 hg').1 (by simp [hdef]))
  rw [hn] at hsz; cases hsz
  exact of_decide_eq_true hpos

/-- **The objects of a startup memory have positive sizes**, for units
that lower at either flag: the units' (`TypedAt fl`), the environment's external objects and its own static
storage (`InitMem`, C17 6.2.6.1p2). -/
theorem objPos_init {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {m₀ : C.Mem}
    (hl : ps.mapM (lowerAt fl) = .ok us) (ht : ∀ p ∈ ps, Frontend.TypedAt fl p ∧ Proof.Progress.Scoped p)
    (hm : C.InitMem (srcL ps) m₀) : CStep.ObjPos m₀ := by
  intro b blk hb _ hob
  by_cases hs : b < (srcL ps).syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    cases hib with
    | fnUnit _ hk => simp [C.Block.isObject, hk] at hob
    | fnEnv _ _ hk => simp [C.Block.isObject, hk] at hob
    | objUnit hd hsz _ hsize => rw [hsize]; exact objDef_pos ht (by rw [hd]; exact List.mem_singleton_self _) hsz
    | objEnv _ _ _ _ _ _ _ _ hpos _ => exact hpos
  · by_cases hss : b < (srcL ps).syms.length + (srcL ps).strs.length
    · rw [strs_nil_of_lower hl] at hss; exact absurd hss hs
    by_cases hn : b < m₀.next
    · obtain ⟨blk', hb', hst⟩ := hm.envStatic b (Nat.le_of_not_lt hss) hn
      rw [hb] at hb'; cases hb'
      exact hst.2.2.2.2.2.1
    · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

/-- **The facts of the first slice.** -/
theorem sliceFacts : SliceFacts :=
  ⟨fun hl _ => sliceFacts_setting hl, fun hl ht hm => objPos_init hl ht hm⟩

end VerifiedCC.Proof.Lower
