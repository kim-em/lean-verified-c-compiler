/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallFacts
import VerifiedCC.Proof.Common.CompatSig

/-!
# Calls into a variadic definition: what both sides agree on

The facts the simulation of `C.CallStep.internalVa` by `Lc`'s
`CallStep.internal` with a variadic entry (`IR.VaEntry.va`) needs
(varargs-defs 1a-i-L):

* `snapLens_cslice`, `snapLens_elem`, `snapLens_sliceAtQ`,
  `snapLens_fltQ`, `argList_snap`: the types of a typed call's arguments
  have no variable length, so C's snapshot of them (`C.snapLens`) is the
  identity: the trailing types C lays out are the ones the call's
  signature records (`Sig.vaTys`);
* `argsOK_take`, `pw_take`: the named arguments of a variadic call agree
  with the parameters as a call that is not variadic does (`C.ArgsOK`);
* `paramsCompatIn_length`, `compatTy_fun_variadic`: a function type
  compatible with a prototyped variadic one is prototyped and variadic,
  with as many parameters (`C.funCompatIn`);
* `mapM_append_some`, `sigOf?_prefix`, `call_sigFits_va`,
  `typed_params_length`, `callTarget_va`, `vaTys_eq`, `func_va_some`,
  the call's signature fits the definition's lowering
  (`IR.SigFits`), its trailing types are the ones C lays out, and the
  lowering records C's offsets past the named parameters;
* `setAt_ext`, `vaInstall_ext`, `memEq_vaEntry`: C's entry memory is
  `Lc`'s up to the environment's definitions (`C.Mem.MemEq`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### No variable length in a typed argument -/

mutual
/-- A slice type has no variable length: C's snapshot keeps it. -/
theorem snapLens_cslice {es : Array EnumInfo} (a : C.Act) (m : C.Mem) :
    ∀ (t : CType) {τ : Slice.Ty}, Slice.CType.slice? es t = some τ → C.snapLens a m t = t
  | .int _, _, _ => rfl
  | .pointer (.mk t q w), τ, h => by
    have ht : C.snapLens a m t = t := by
      cases t with
      | composite c => rfl
      | void => rfl
      | function f =>
        -- A pointer to a function of the slice (fn-ptr F3a): its result
        -- is `void`, a slice type or (fn-ptr F3c) `float` or `double`,
        -- which have no variable length.
        obtain ⟨⟨r, rq, rw⟩, ps, v, pr⟩ := f
        have hr : C.snapLens a m r = r := by
          cases hrs : Slice.CType.slice? es r with
          | some t => exact snapLens_cslice a m r hrs
          | none =>
            cases r with
            | void => rfl
            | _ => first | rfl | simp [Slice.CType.slice?, Slice.fnRet?, Slice.QualType.slice?, Slice.sigPart?,
                Slice.QualType.flt?, hrs] at h
        simp only [C.snapLens, hr]
      | _ =>
        simp only [Slice.CType.slice?] at h
        obtain ⟨τ', hτ', -⟩ := Option.map_eq_some_iff.1 h
        exact snapLens_elem a m _ hτ'
    simp only [C.snapLens, ht]
  | .void, _, h => by simp [Slice.CType.slice?] at h
  | .enum _, _, _ => rfl
  | .float _, _, h => by simp [Slice.CType.slice?] at h
  | .complex _, _, h => by simp [Slice.CType.slice?] at h
  | .array _ _, _, h => by simp [Slice.CType.slice?] at h
  | .function _, _, h => by simp [Slice.CType.slice?] at h
  | .composite _, _, h => by simp [Slice.CType.slice?] at h
  | .nullptr, _, h => by simp [Slice.CType.slice?] at h
  | .atomic _ _ _, _, h => by simp [Slice.CType.slice?] at h

/-- Nor has an element type of the slice. -/
theorem snapLens_elem {es : Array EnumInfo} (a : C.Act) (m : C.Mem) :
    ∀ (q : QualType) {τ : Slice.Ty}, Slice.QualType.elem? es q = some τ → C.snapLens a m q.ty = q.ty
  | .mk (.array e (.fixed n)) q w, τ, h => by
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · simp [C.snapLens, QualType.ty]
    rw [Slice.elem_arr hnc] at h
    split at h
    · obtain ⟨τ', hτ', -⟩ := Option.map_eq_some_iff.1 h
      have he := snapLens_elem a m e hτ'
      obtain ⟨t, q', w'⟩ := e
      simp only [QualType.ty] at he ⊢
      simp only [C.snapLens, he]
    · cases h
  | .mk (.array _ .incomplete) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.array _ (.variable _)) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.array _ .unspecified) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.float _) _ _, _, _ => rfl
  | .mk (.int k) q w, τ, h => rfl
  | .mk (.pointer p) q w, τ, h => by
    simp only [Slice.QualType.elem?] at h
    split at h
    · exact snapLens_cslice a m (.pointer p) h
    · cases h
  | .mk .void _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.enum _) _ _, _, _ => rfl
  | .mk (.complex _) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.function _) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.composite _) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk .nullptr _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.atomic _ _ _) _ _, _, h => by simp [Slice.QualType.elem?, Slice.CType.slice?] at h
end

mutual
/-- A slice type of `sliceV?` has no variable length: C's snapshot keeps
it (`snapLens_cslice` at `vol := true`). -/
theorem snapLens_csliceV {es : Array EnumInfo} (a : C.Act) (m : C.Mem) :
    ∀ (t : CType) {τ : Slice.Ty}, Slice.CType.sliceV? es t = some τ → C.snapLens a m t = t
  | .int _, _, _ => rfl
  | .pointer (.mk t q w), τ, h => by
    have ht : C.snapLens a m t = t := by
      cases t with
      | composite c => rfl
      | void => rfl
      | function f =>
        -- Its result is `void`, of `sliceV?` or `slice?`, or floating
        -- (`Slice.CType.sliceV?`, `Slice.fnRet?`, `Slice.sigPart?`).
        obtain ⟨⟨r, rq, rw⟩, ps, v, pr⟩ := f
        have hr : C.snapLens a m r = r := by
          cases hrv : Slice.CType.sliceV? es r with
          | some t => exact snapLens_csliceV a m r hrv
          | none =>
            cases hrs : Slice.CType.slice? es r with
            | some t => exact snapLens_cslice a m r hrs
            | none =>
              cases r with
              | void => rfl
              | _ => first | rfl | simp [Slice.CType.sliceV?, Slice.fnRet?, Slice.QualType.slice?,
                  Slice.QualType.sliceV?, Slice.sigPart?, Slice.QualType.flt?, hrs, hrv] at h
        simp only [C.snapLens, hr]
      | _ =>
        simp only [Slice.CType.sliceV?] at h
        obtain ⟨τ', hτ', -⟩ := Option.map_eq_some_iff.1 h
        exact snapLens_elemV a m _ hτ'
    simp only [C.snapLens, ht]
  | .void, _, h => by simp [Slice.CType.sliceV?] at h
  | .enum _, _, _ => rfl
  | .float _, _, h => by simp [Slice.CType.sliceV?] at h
  | .complex _, _, h => by simp [Slice.CType.sliceV?] at h
  | .array _ _, _, h => by simp [Slice.CType.sliceV?] at h
  | .function _, _, h => by simp [Slice.CType.sliceV?] at h
  | .composite _, _, h => by simp [Slice.CType.sliceV?] at h
  | .nullptr, _, h => by simp [Slice.CType.sliceV?] at h
  | .atomic _ _ _, _, h => by simp [Slice.CType.sliceV?] at h

/-- Nor has an element type of `elemV?`. -/
theorem snapLens_elemV {es : Array EnumInfo} (a : C.Act) (m : C.Mem) :
    ∀ (q : QualType) {τ : Slice.Ty}, Slice.QualType.elemV? es q = some τ → C.snapLens a m q.ty = q.ty
  | .mk (.array e (.fixed n)) q w, τ, h => by
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · simp [C.snapLens, QualType.ty]
    rw [Slice.elemV_arr hnc] at h
    split at h
    · obtain ⟨τ', hτ', -⟩ := Option.map_eq_some_iff.1 h
      have he := snapLens_elemV a m e hτ'
      obtain ⟨t, q', w'⟩ := e
      simp only [QualType.ty] at he ⊢
      simp only [C.snapLens, he]
    · cases h
  | .mk (.array _ .incomplete) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.array _ (.variable _)) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.array _ .unspecified) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.float _) _ _, _, _ => rfl
  | .mk (.int k) q w, τ, h => rfl
  | .mk (.pointer p) q w, τ, h => by
    simp only [Slice.QualType.elemV?] at h
    split at h
    · exact snapLens_csliceV a m (.pointer p) h
    · cases h
  | .mk .void _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.enum _) _ _, _, _ => rfl
  | .mk (.complex _) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.function _) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.composite _) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk .nullptr _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | .mk (.atomic _ _ _) _ _, _, h => by simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
end

/-- A slice type at the flag `vol` has no variable length. -/
theorem snapLens_sliceAtQ {es : Array EnumInfo} (a : C.Act) (m : C.Mem) {vo : Bool} {q : QualType}
    (h : (Slice.QualType.sliceAt? es vo q).isSome = true) : C.snapLens a m q.ty = q.ty := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_ty (sliceV_of_sliceAt hτ)
  exact snapLens_csliceV a m t ht

/-- Nor has a floating type of the slice. -/
theorem snapLens_fltQ (a : C.Act) (m : C.Mem) {q : QualType} (h : (Slice.QualType.flt? q).isSome = true) :
    C.snapLens a m q.ty = q.ty := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨ht, -, -⟩ := Progress.flt?_inv hk
  rw [ht]; rfl

/-- **The arguments of a typed call have no variable length**, at
either flag: C's snapshot of their types is the identity. This is the
current slice, which has no variably modified type (`slice?` refuses
them); a slice with them would need the snapshot in `Sig.vaTys`. -/
theorem argList_snap {am : Bool} (a : C.Act) (m : C.Mem) {X : Typed.Ctx} {vo : Bool} : ∀ {fl : Bool} {es : List Ast.Expr} {qs : List QualType},
    Typed.argList X es qs fl false vo am = true → ∀ x ∈ es, C.snapLens a m x.ty.ty = x.ty.ty
  | _, [], [], _, x, hx => by cases hx
  | false, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · have hs : (Typed.tyOf X.P.enums x vo).isSome = true := by rw [h.1.1.2]; exact h.1.2
      rw [tyOf_eq] at hs
      exact snapLens_sliceAtQ a m hs
    · exact argList_snap a m h.2 x hx
  | true, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨⟨-, hsv⟩, hq⟩, -⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq, Progress.optFk_beq] at hsv
      rcases hq with hq | hq
      · refine snapLens_sliceAtQ (es := X.P.enums) (vo := vo) a m ?_
        have e1 := hsv.1; cases vo <;> (simp only [Slice.QualType.sliceAt?] at e1 ⊢; rw [e1]; exact hq)
      · exact snapLens_fltQ a m (by rw [hsv.2]; exact hq)
    · exact argList_snap a m h.2 x hx
  | fl, [], _ :: _, h, _, _ => by cases fl <;> simp [Typed.argList] at h
  | fl, _ :: _, [], h, _, _ => by cases fl <;> simp [Typed.argList] at h

/-! ### The named arguments -/

/-- **The named arguments of a variadic call** agree with the parameters
as a call's that is not variadic do. -/
theorem argsOK_take {T : Target} {compat : CType → CType → Prop} {exc : Bool} :
    ∀ {as ps : List CType} {vs : List C.Val}, C.ArgsOK T compat exc true as ps vs →
      C.ArgsOK T compat exc false (as.take ps.length) ps (vs.take ps.length) ∧
        ps.length ≤ as.length ∧ ps.length ≤ vs.length
  | _, _, _, .nil => ⟨.nil, Nat.le_refl _, Nat.le_refl _⟩
  | _, _, _, .extra _ => ⟨.nil, Nat.zero_le _, Nat.zero_le _⟩
  | _, _, _, .cons hc h =>
    have ih := argsOK_take h
    ⟨.cons hc ih.1, Nat.succ_le_succ ih.2.1, Nat.succ_le_succ ih.2.2⟩

theorem pw_take {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β} (n : Nat), Pw R l r →
    Pw R (l.take n) (r.take n)
  | _, _, 0, _ => by simp only [List.take_zero]; exact .nil
  | _, _, _ + 1, .nil => .nil
  | _, _, n + 1, .cons h hs => .cons h (pw_take n hs)

/-! ### Compatible variadic types -/

/-! ### The signature of a call into a variadic definition -/

theorem mapM_append_some {α β : Type} {f : α → Option β} :
    ∀ {xs ys : List α} {zs : List β}, (xs ++ ys).mapM f = some zs →
      ∃ zs₁, xs.mapM f = some zs₁ ∧ zs₁ <+: zs ∧ zs₁.length = xs.length
  | [], _, _, _ => ⟨[], rfl, List.nil_prefix, rfl⟩
  | x :: xs, ys, zs, h => by
    simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs', hzs', rfl⟩ := h
    obtain ⟨zs₁, h₁, hp, hl⟩ := mapM_append_some hzs'
    refine ⟨z :: zs₁, ?_, List.cons_prefix_cons.2 ⟨rfl, hp⟩, by simp [hl]⟩
    simp [List.mapM_cons, hz, h₁]

/-- **The signature of a type's prototype prefix**: a type whose
parameters start another's, with its result, has a signature whose
parameters and marks start the other's, with its result
(`IR.SigFits`). -/
theorem sigOf?_prefix {es : Array EnumInfo} {T : Target} {fl : Bool} {r : QualType} {ps qs : List QualType} {v v' p p' : Bool} {s' : Sig}
    (h : sigOf? es T (.mk r (ps ++ qs) v' p') fl = some s') :
    ∃ s, sigOf? es T (.mk r ps v p) fl = some s ∧ s.params <+: s'.params ∧ s.ret = s'.ret ∧
      s.fnParams = s'.fnParams.take s.params.length ∧ s.fnRet = s'.fnRet := by
  simp only [sigOf?, FunType.params, FunType.ret, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨zs, hzs, h⟩ := h
  obtain ⟨zs₁, h₁, hp, hl⟩ := mapM_append_some hzs
  have hm : fnMarks ps = (fnMarks (ps ++ qs)).take zs₁.length := by
    simp [fnMarks, hl, List.map_append, List.take_left']
  split at h
  · cases h
    exact ⟨_, ⟨zs₁, h₁, rfl⟩, hp, rfl, hm, rfl⟩
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨{ params := zs₁, ret := some t, fnParams := fnMarks ps, fnRet := isFnPtr r.ty }, ⟨zs₁, h₁, ?_⟩, hp, rfl,
      hm, rfl⟩
    simp [ht]

theorem mapM_append_split {α β : Type} {f : α → Option β} :
    ∀ {xs ys : List α} {zs : List β}, (xs ++ ys).mapM f = some zs →
      ∃ zs₁ zs₂, xs.mapM f = some zs₁ ∧ ys.mapM f = some zs₂ ∧ zs = zs₁ ++ zs₂
  | [], ys, zs, h => ⟨[], zs, rfl, by simpa using h, rfl⟩
  | x :: xs, ys, zs, h => by
    simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs', hzs', rfl⟩ := h
    obtain ⟨zs₁, zs₂, h₁, h₂, rfl⟩ := mapM_append_split hzs'
    exact ⟨z :: zs₁, zs₂, by simp [List.mapM_cons, hz, h₁], h₂, rfl⟩

/-- **A type the lowering takes fits as a trailing argument's**
(`IR.VaTyFits`): where C lays it out, its class and chunk are those of
its lowered IR type. -/
theorem vaTyFits_of_styOf? {es : Array EnumInfo} {c : CType} {fl : Bool} {t : Sty} (h : styOf? es Target.x86_64_linux c fl = some t) :
    VaTyFits c t := by
  intro k ch hk hch
  by_cases he : ∃ e, c = .enum e
  · obtain ⟨e, rfl⟩ := he; simp [C.vaClass, C.vaWords] at hk
  cases fl <;> cases c <;> (try (exact absurd ⟨_, rfl⟩ he)) <;> simp only [styOf?] at h <;> (try (cases h; done))
  case false.pointer | true.pointer =>
    cases h
    simp only [C.vaClass, C.vaWords, C.scalarSize] at hk
    cases hk
    rename_i q
    rcases q with ⟨ty, _, _⟩
    cases ty <;> simp only [C.chunkOf] at hch <;> cases hch <;> exact ⟨rfl, trivial⟩
  case true.float fk =>
    cases fk <;> cases h <;>
      simp (config := {decide := true}) [C.vaClass, C.chunkOf, C.fltFmt, Target.x86_64_linux] at hk hch <;>
      subst_vars <;> exact ⟨rfl, rfl⟩
  all_goals
    rename_i ik
    cases ik <;> simp only at h <;> (try (cases h; done)) <;>
      simp (config := {decide := true}) [bitsOf, Target.intWidth, Target.isSigned, Target.x86_64_linux] at h <;>
      subst h <;>
      simp (config := {decide := true}) [C.vaClass, C.vaWords, C.scalarSize, C.chunkOf, Target.x86_64_linux,
        Target.isSigned] at hk hch <;>
      subst hk hch <;> exact ⟨rfl, rfl⟩

/-- **A type the lowering takes has its lowered IR type's class**
(`IR.vaClassOfSty`), the class `C.vaFixed` places a named parameter of it
at. -/
theorem vaClass_of_styOf? {es : Array EnumInfo} {c : CType} {fl : Bool} {t : Sty} (h : styOf? es Target.x86_64_linux c fl = some t)
    (hne : ∀ e, c ≠ .enum e) :
    C.vaClass Target.x86_64_linux c = some (vaClassOfSty t) := by
  by_cases he : ∃ e, c = .enum e
  · obtain ⟨e, rfl⟩ := he; exact absurd rfl (hne e)
  cases fl <;> cases c <;> (try (exact absurd ⟨_, rfl⟩ he)) <;> simp only [styOf?] at h <;> (try (cases h; done))
  case false.pointer | true.pointer =>
    cases h; rfl
  case true.float fk =>
    cases fk <;> simp (config := {decide := true}) [C.fltFmt, Target.x86_64_linux] at h <;> subst h <;> rfl
  all_goals
    rename_i ik
    cases ik <;> simp only at h <;> (try (cases h; done)) <;>
      simp (config := {decide := true}) [bitsOf, Target.intWidth, Target.isSigned, Target.x86_64_linux] at h <;>
      subst h <;> rfl

/-- A named parameter's received type has its declared type's class
(`Slice.checkFunction`: the two are the same up to typedef names, the
declared one of a slice type at the flag `vo`, or of one floating type). -/
theorem vaClass_incoming {es : Array EnumInfo} {q q' : QualType} {fl vo : Bool}
    (he : q.ty.erase = q'.ty.erase)
    (hf : fl = true → Slice.QualType.flt? q = Slice.QualType.flt? q')
    (hp : (Slice.QualType.sliceAt? es vo q').isSome = true ∨ (fl = true ∧ (Slice.QualType.flt? q').isSome = true)) :
    C.vaClass Target.x86_64_linux q.ty.nonAtomic = C.vaClass Target.x86_64_linux q'.ty := by
  rcases hp with h | ⟨rfl, h⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w⟩ := q
    obtain ⟨t', qs', w', rfl, ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨p', τ', rfl, -⟩⟩ := sliceAt_shape hτ
    · change t.erase = _ at he
      cases t <;> simp [CType.erase, QualType.ty] at he
      subst he; rfl
    · change t.erase = _ at he
      cases t <;> simp [CType.erase, QualType.ty] at he
      subst he; rfl
    · change t.erase = _ at he
      cases t <;> simp [CType.erase, QualType.ty] at he
      rfl
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨e', -, -⟩ := Progress.flt?_inv hk
    obtain ⟨e, -, -⟩ := Progress.flt?_inv ((hf rfl).trans hk)
    rw [e, e']; rfl

/-- **A named parameter's received type, as `C.vaFixed` places it, has
the class of its declared type's lowered IR type** (`vaClass_incoming`):
an enumerated one at its compatible integer type (`C.vaTy`), which is the
type the lowering gives it (`styOf?_enum_inv`). -/
theorem vaClass_vaTy_incoming {es : Array EnumInfo} {q q' : QualType} {fl vo : Bool} {t : Sty}
    (he : q.ty.erase = q'.ty.erase)
    (hf : fl = true → Slice.QualType.flt? q = Slice.QualType.flt? q')
    (hp : (Slice.QualType.sliceAt? es vo q').isSome = true ∨ (fl = true ∧ (Slice.QualType.flt? q').isSome = true))
    (hst : styOf? es Target.x86_64_linux q'.ty fl = some t) :
    C.vaClass Target.x86_64_linux (C.vaTy es q.ty.nonAtomic) = some (vaClassOfSty t) := by
  rcases hp with h | ⟨rfl, h⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t0, qs, w⟩ := q
    obtain ⟨t', qs', w', rfl, ⟨k, -, rfl | ⟨e, rfl, -⟩, -⟩ | ⟨p', τ', rfl, -⟩⟩ := sliceAt_shape hτ
    · change t0.erase = _ at he
      cases t0 <;> simp [CType.erase, QualType.ty] at he
      subst he
      exact vaClass_of_styOf? hst (fun _ h => by cases h)
    · change t0.erase = _ at he
      cases t0 <;> simp [CType.erase, QualType.ty] at he
      subst he
      obtain ⟨info, -, -, hk', hst'⟩ := styOf?_enum_inv hst
      simp only [QualType.ty, CType.nonAtomic, C.vaTy, Slice.enumSliceKind?_enumKind hk']
      exact vaClass_of_styOf? hst' (fun _ h => by cases h)
    · change t0.erase = _ at he
      cases t0 <;> simp [CType.erase, QualType.ty] at he
      cases fl <;> simp only [QualType.ty, styOf?] at hst <;> cases hst <;> rfl
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨e', -, -⟩ := Progress.flt?_inv hk
    obtain ⟨e, -, -⟩ := Progress.flt?_inv ((hf rfl).trans hk)
    rw [e]; rw [e'] at hst
    exact vaClass_of_styOf? hst (fun _ h => by cases h)

/-- **`C.vaFixed` over types of the classes of IR types** is `IR.fvaFix`
over these. -/
theorem vaFixed_fvaFix : ∀ {cs : List CType} {ts : List Sty} {gp fp o : Nat} {x : Nat × Nat × Nat},
    Pw (fun c t => C.vaClass Target.x86_64_linux c = some (vaClassOfSty t)) cs ts →
    C.vaFixed Target.x86_64_linux gp fp o cs = some x → x = fvaFix gp fp o ts
  | [], [], _, _, _, _, .nil, h => by cases h; rfl
  | _ :: _, _ :: _, gp, fp, o, _, .cons hc hr, h => by
    simp only [C.vaFixed, hc] at h
    simp only [fvaFix]; exact vaFixed_fvaFix hr h

/-- The trailing types of a call fit the IR types they are passed at. -/
theorem forall₂_vaTyFits {es : Array EnumInfo} {fl : Bool} : ∀ {qs : List QualType} {zs : List Sty},
    qs.mapM (fun q => styOf? es Target.x86_64_linux q.ty fl) = some zs → VaTysFit (qs.map (·.ty)) zs
  | [], zs, h => by simp at h; subst h; exact .nil
  | q :: qs, zs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, zs', hzs', rfl⟩ := h
    exact .cons (vaTyFits_of_styOf? hz) (forall₂_vaTyFits hzs')

/-- **A call into a variadic definition fits it** (`IR.SigFits`): the
call passes its arguments at the type `Slice.callType`, the call type's
named parameters then the trailing arguments' types, whose signature
starts with the call type's prototype's, the definition's
(`sigOf?_compatIn`), and records the trailing arguments' C types
(`vaTysOf`), which fit the lowered types it passes them at
(`forall₂_vaTyFits`). -/
theorem call_sigFits_va {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {cargs : Array Expr} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} {x : Nat × Nat × Nat}
    (hP : L.enums u₁ = P.enums) (hdp : d.type.prototyped = true) (hdv : d.type.variadic = true)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some { sig with vaTys := [], va := false })
    (hvt : sig.vaTys = vaTysOf fty cargs) (hvb : sig.va = vaCallOf fty)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty)) (hva : fn.va = some x) :
    SigFits fn.va fn.sig sig := by
  obtain ⟨hfp, hfv, -⟩ := Progress.compatTy_fun_variadic hc hdv hdp
  have hvb' : sig.va = true := by rw [hvb, vaCallOf, hfp, hfv]; rfl
  obtain ⟨-, hfs, -⟩ := func_inv hf hm
  rw [Frontend.Slice.defType_of_prototyped hdp, ← hP] at hfs
  obtain ⟨R, -, -, hc'⟩ := hc
  simp only [C.tyCompatIn] at hc'
  obtain ⟨r, ps, v, p⟩ := fty
  simp only [FunType.prototyped, FunType.variadic] at hfp hfv
  subst hfp hfv
  have hct : Frontend.Slice.callType (.mk r ps true true) cargs =
      .mk r (ps ++ (cargs.toList.drop ps.length).map (·.ty)) false true := by
    simp [Frontend.Slice.callType, FunType.variadic, FunType.params, FunType.ret]
  rw [hct] at hsig
  obtain ⟨s, hs, hp, hr, hm, hfr⟩ := sigOf?_prefix (v := true) (p := true) hsig
  have he : fn.sig = s := VerifiedCC.Proof.Common.sigOf?_compatLinked Target.x86_64_linux hc' hdp rfl hfs hs
  subst he
  rw [hva]
  simp only [SigFits, Option.isSome_some, ↓reduceIte]
  refine ⟨hp, hr, hm, hfr, ?_, hvb'⟩
  have hq : (ps ++ (cargs.toList.drop ps.length).map (·.ty)).mapM (fun q => styOf? (L.enums u₂) Target.x86_64_linux q.ty fl) =
      some sig.params := sigOf?_params hsig
  obtain ⟨zs₁, zs₂, h₁, h₂, he⟩ := mapM_append_split hq
  have hs₁ : ps.mapM (fun q => styOf? (L.enums u₂) Target.x86_64_linux q.ty fl) = some fn.sig.params := sigOf?_params hs
  rw [h₁] at hs₁; cases hs₁
  rw [he, List.drop_left, hvt]
  have h3 := forall₂_vaTyFits h₂
  simpa [vaTysOf, FunType.prototyped, FunType.variadic, FunType.params, List.map_map, Function.comp_def] using h3

/-- **A variadic definition has a prototype**: a variadic definition
`Typed.func` accepts has one (`Typed.func_variadicProto`), whatever call
reaches it. -/
theorem callTarget_va {am : Bool} {fl vo mem : Bool} {T : Target} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (htf : Typed.func T P d body fl false vo am false mem = true) (hv : d.type.variadic = true) : d.type.prototyped = true :=
  Typed.func_variadicProto htf hv

theorem sig_noArg {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {s : Sig}
    {fty : FunType} {cargs : Array Expr} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} (hP : L.enums u₁ = P.enums)
    (hfs : sigOf? P.enums Target.x86_64_linux (Frontend.Slice.defType d body) fl = some s)
    (hdp : (Frontend.Slice.defType d body).params = []) (hfp : fty.prototyped = false) (hfn : fty.params = []) (hca : cargs = #[])
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty)) :
    s = sig := by
  rw [VerifiedCC.Proof.Common.sigOf?_retOnly_of_nil _ hdp] at hfs
  have hr : VerifiedCC.Proof.Common.retOnly (Frontend.Slice.defType d body) = VerifiedCC.Proof.Common.retOnly d.type := by
    simp only [VerifiedCC.Proof.Common.retOnly, Frontend.Slice.defType]; split <;> rfl
  rw [hr, ← hP] at hfs
  rw [Frontend.Slice.callType_noArg hfp hfn hca] at hsig
  obtain ⟨R, -, -, hc⟩ := hc
  simp only [C.tyCompatIn] at hc
  exact VerifiedCC.Proof.Common.sigOf?_compatLinked Target.x86_64_linux (VerifiedCC.Proof.Common.funCompatIn_retOnly hc)
    rfl rfl hfs hsig

/-- **The signature of a call with no argument through a type without a
prototype** (`Slice.NoArgCall`: `T f();` called as `f()`, lowered at
`T (void)`, `Slice.callType_noArg`) is the definition's it reaches, when
C's check of the arguments (`C.ArgsOK`, C17 6.5.2.2p6) gives the
definition no parameter: the definition is entered at a type with no
parameter (`typed_params_length`), whose result is compatible with the
call's (`Common.funCompatIn_retOnly`), so both are their results alone
(`Common.retOnly`), which lower alike. -/
theorem call_sig_noArg {am : Bool} {fl vo mem : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {cargs : Array Expr} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} (hP : L.enums u₁ = P.enums)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    (htf : Typed.func Target.x86_64_linux P d body fl false vo am false mem = true) (hfp : fty.prototyped = false) (hfn : fty.params = []) (hca : cargs = #[])
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty)) (hb : body.params.toList = []) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf hm
  have hdp : (Frontend.Slice.defType d body).params = [] := by
    have := Progress.typed_params_length htf
    rw [hb] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  exact sig_noArg hP hfs hdp hfp hfn hca hsig hc

/-- The arguments a call passes to a definition that is not variadic
agree with its parameters in number (`C.ArgsOK`): with no argument, it
has none. -/
theorem argsOK_nil_params {T : Target} {compat : CType → CType → Prop} {exc : Bool} {ps : List CType} {vs : List C.Val}
    (h : C.ArgsOK T compat exc false [] ps vs) : ps = [] := by
  cases h with
  | nil => rfl
  | extra hv => cases hv

/-- **The trailing argument types** a call into a variadic definition
records (`Sig.vaTys`, `vaTysOf`) are the ones C lays out: past the
definition's parameters, as many as the call's prototype has, and kept by
C's snapshot (`argList_snap`). -/
theorem vaTys_eq {am : Bool} {fl vo mem : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fty : FunType}
    {cargs : Array Expr} {L : C.Linked} {u₁ u₂ : Nat} {a : C.Act} {m : C.Mem}
    (hdp : d.type.prototyped = true) (hdv : d.type.variadic = true)
    (htf : Typed.func Target.x86_64_linux P d body fl false vo am false mem = true)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (hsnap : ∀ x ∈ cargs.toList, C.snapLens a m x.ty.ty = x.ty.ty) :
    vaTysOf fty cargs = (cargs.toList.map (C.snapLens a m ·.ty.ty)).drop body.params.size := by
  obtain ⟨hfp, hfv, hl⟩ := Progress.compatTy_fun_variadic hc hdv hdp
  have hn : fty.params.length = body.params.size := by
    rw [hl, ← Frontend.Slice.defType_of_prototyped hdp body, ← Progress.typed_params_length htf, Array.length_toList]
  rw [List.map_congr_left hsnap]
  simp [vaTysOf, hfp, hfv, hn, List.map_drop]

/-- A variadic definition's lowering records the offsets C computes past
its named parameters (`Lower.vaOf`, `C.vaFixed`). -/
theorem func_va_some {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {x : Nat × Nat × Nat} (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hdv : d.type.variadic = true)
    (hx : C.vaFixed Target.x86_64_linux 0 C.vaGpEnd 0 (body.params.toList.map (C.vaTy P.enums ·.incoming.ty.nonAtomic)) =
      some x) :
    fn.va = some x := by
  have h := func_va hf
  simp only [vaOf, hdv, ↓reduceIte, LeanCFrontend.Ast.Program.view_enums, hx] at h
  injection h with h; exact h.symm


/-! ### The entry's memory, up to the environment's definitions -/

theorem setAt_ext {d} (m : C.Mem) (b off : Nat) (bs : List C.AByte) :
    (m.setAt b off bs).withExt d = (m.withExt d).setAt b off bs := by
  unfold C.Mem.setAt
  cases h : m.blocks b with
  | none => simp only [show (m.withExt d).blocks b = none from h]
  | some blk => simp only [show (m.withExt d).blocks b = some blk from h]; rfl

theorem vaInstall_ext {d} (R O : Nat) (lay : List C.VaSlot) :
    ∀ m : C.Mem, (m.vaInstall R O lay).withExt d = (m.withExt d).vaInstall R O lay := by
  induction lay with
  | nil => intro m; rfl
  | cons x r ih =>
    intro m
    obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := x
    cases pl with
    | reg off =>
      simp only [C.Mem.vaInstall]
      rw [ih, ← setAt_ext]; rfl
    | ovf off =>
      simp only [C.Mem.vaInstall]
      rw [ih, ← setAt_ext]; rfl

/-- **The memory of a variadic entry, up to the environment's
definitions**: C's areas and layout after its binding (on `Lc`'s memory
with C's `extCalls`) are `Lc`'s (`IR.vaAlloc`). -/
theorem memEq_vaEntry (m : C.Mem) (e : String → Option (Nat × List C.ExtCall)) (osz : Nat) (lay : List C.VaSlot) :
    C.Mem.MemEq ((((m.withExt e).alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped
        (.object true) .unit false).1.vaInstall ((m.withExt e).alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).2
        (((m.withExt e).alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped
          (.object true) .unit false).2 lay)
      ((IR.vaAlloc m osz).1.vaInstall (IR.vaAlloc m osz).2.1 (IR.vaAlloc m osz).2.2 lay) := by
  have h : (((m.withExt e).alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped
        (.object true) .unit false).1.vaInstall ((m.withExt e).alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).2
        (((m.withExt e).alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped
          (.object true) .unit false).2 lay =
      ((IR.vaAlloc m osz).1.vaInstall (IR.vaAlloc m osz).2.1 (IR.vaAlloc m osz).2.2 lay).withExt e := by
    rw [vaInstall_ext]; rfl
  rw [h]; rfl

end VerifiedCC.Proof.Lower
