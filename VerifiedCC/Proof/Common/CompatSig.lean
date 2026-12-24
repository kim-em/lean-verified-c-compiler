/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Frontend.IntKindFacts

/-!
# Compatible types have the same lowered signature

A fact about C types alone (no lane's semantics): compatible types
(`C.tyCompat`, C17 6.2.7p1) lower to the same scalar type (`styOf?`), and
compatible prototyped function types (6.7.6.3p15) to the same signature
(`sigOf?`). So an external call checked against the environment's
definition (`C.ExtCallOK`: every declaration of the function compatible
with the definition's type `t`, 6.2.7p2, and the call's type compatible
with `t`, 6.5.2.2p9) agrees with every prototyped declaration: the
call's signature is the declaration's, or, for a variadic declaration,
starts with its parameters and has its result (`Lc.DeclSigOK`; the call
is lowered at `Slice.callType`; `extSigOK_of_extCallOK`), though compatibility is not transitive: the
lowered signature forgets what makes it fail (array lengths, pointees).
Across units (`C.tyCompatIn`) an enumerated type may be compatible with
an integer type (C17 6.7.2.2p4), which `sigOf?` lowers where it fails on
the enumerated type; so the theorems there assume a successful lowering
on one side and read the other through its unit's table (`sigOfK?`).
This holds at either flag `fl` of the floats slice (`styOf?` and `sigOf?` at `fl`): compatible floating
types are the same floating type (6.2.7p1), so they lower alike.
-/

namespace VerifiedCC.Proof.Common

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile.Lower

theorem tyCompat_void_left {t : CType} (h : C.tyCompat .void t = true) : t = .void := by
  cases t <;> simp_all [C.tyCompat]

theorem tyCompat_void_right {t : CType} (h : C.tyCompat t .void = true) : t = .void := by
  cases t <;> simp_all [C.tyCompat]

/-- **Compatible types lower alike.** -/
theorem styOf?_compat {es : Array EnumInfo} (T : Target) {fl : Bool} {t t' : CType} (h : C.tyCompat t t' = true) :
    styOf? es T t fl = styOf? es T t' fl := by
  cases fl <;> cases t <;> cases t' <;> simp_all [C.tyCompat, styOf?]
  all_goals rename_i k k'
  all_goals first
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (cases k <;> cases k' <;> first | rfl | exact absurd h (by decide))

/-- **Compatible types lower alike** as parameters and results
(`sigStyOf?`). -/
theorem sigStyOf?_compat {es : Array EnumInfo} (T : Target) {fl : Bool} {t t' : CType} (h : C.tyCompat t t' = true) :
    sigStyOf? es T t fl = sigStyOf? es T t' fl := by
  cases t <;> cases t' <;> simp only [C.tyCompat, Bool.false_eq_true] at h <;>
    simp only [sigStyOf?] <;> exact styOf?_compat T h

theorem mapM_styOf?_compat {es : Array EnumInfo} (T : Target) {fl : Bool} :
    ∀ {ps ps' : List QualType}, C.paramsCompat ps ps' = true →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = ps'.mapM (fun q => sigStyOf? es T q.ty fl)
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [C.paramsCompat, Bool.and_eq_true] at h
    rw [List.mapM_cons, List.mapM_cons, mapM_styOf?_compat T h.2]
    simp only [QualType.ty, sigStyOf?_compat T h.1]
  | [], _ :: _, h => by simp [C.paramsCompat] at h
  | _ :: _, [], h => by cases ‹QualType› <;> simp [C.paramsCompat] at h

/-- Compatible types are pointers to functions alike (`isFnPtr`). -/
theorem isFnPtr_compat {t t' : CType} (h : C.tyCompat t t' = true) : isFnPtr t = isFnPtr t' := by
  cases t <;> cases t' <;> simp only [C.tyCompat, Bool.false_eq_true] at h <;> try rfl
  rename_i a b
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [C.qtCompat, Bool.and_eq_true] at h
  cases ta <;> cases tb <;> simp_all [isFnPtr, C.tyCompat]

theorem map_isFnPtr_compat :
    ∀ {ps ps' : List QualType}, C.paramsCompat ps ps' = true → fnMarks ps = fnMarks ps'
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [C.paramsCompat, Bool.and_eq_true] at h
    have := map_isFnPtr_compat h.2
    simp only [fnMarks, List.map_cons] at this ⊢
    exact (congrArg (· :: _) (isFnPtr_compat h.1 : isFnPtr _ = _)).trans (congrArg _ this)
  | [], _ :: _, h => by simp [C.paramsCompat] at h
  | _ :: _, [], h => by cases ‹QualType› <;> simp [C.paramsCompat] at h

/-- **Compatible prototyped function types have the same signature.** -/
theorem sigOf?_compat {es : Array EnumInfo} (T : Target) {fl : Bool} {f g : FunType} (h : C.funCompat f g = true) (hf : f.prototyped = true)
    (hg : g.prototyped = true) : sigOf? es T f fl = sigOf? es T g fl := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompat, C.qtCompat, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  have hm := mapM_styOf?_compat (es := es) T (fl := fl) hps
  simp only [sigOf?, FunType.params, FunType.ret, QualType.ty] at hm ⊢
  rw [hm, map_isFnPtr_compat hps]
  by_cases hv : r = .void
  · subst hv; rw [tyCompat_void_left hr]
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompat_void_right hr)
    have hs := sigStyOf?_compat (es := es) T (fl := fl) hr
    have hfr := isFnPtr_compat hr
    cases r <;> cases r' <;> simp_all [C.tyCompat]

/-- **Compatible types lower alike**, at either flag. -/
theorem styOf?_compatAt {es : Array EnumInfo} (T : Target) (fl : Bool) {t t' : CType} (h : C.tyCompat t t' = true) :
    styOf? es T t fl = styOf? es T t' fl := by
  cases fl
  · exact styOf?_compat T h
  · cases t <;> cases t' <;> simp_all [C.tyCompat, styOf?]
    all_goals rename_i k k'
    all_goals first
      | (obtain rfl := IntKind.eq_of_beq' h; rfl)
      | (cases k <;> cases k' <;> first | rfl | exact absurd h (by decide))

theorem mapM_styOf?_compatAt {es : Array EnumInfo} (T : Target) (fl : Bool) :
    ∀ {ps ps' : List QualType}, C.paramsCompat ps ps' = true →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = ps'.mapM (fun q => sigStyOf? es T q.ty fl)
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [C.paramsCompat, Bool.and_eq_true] at h
    rw [List.mapM_cons, List.mapM_cons, mapM_styOf?_compatAt T fl h.2]
    simp only [QualType.ty, sigStyOf?_compat T h.1]
  | [], _ :: _, h => by simp [C.paramsCompat] at h
  | _ :: _, [], h => by cases ‹QualType› <;> simp [C.paramsCompat] at h

/-- **Compatible prototyped function types have the same signature**, at
either flag. -/
theorem sigOf?_compatAt {es : Array EnumInfo} (T : Target) (fl : Bool) {f g : FunType} (h : C.funCompat f g = true)
    (hf : f.prototyped = true) (hg : g.prototyped = true) : sigOf? es T f fl = sigOf? es T g fl := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompat, C.qtCompat, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  have hm := mapM_styOf?_compatAt (es := es) T fl hps
  simp only [sigOf?, FunType.params, FunType.ret, QualType.ty] at hm ⊢
  rw [hm, map_isFnPtr_compat hps]
  by_cases hv : r = .void
  · subst hv; rw [tyCompat_void_left hr]
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompat_void_right hr)
    have hs := sigStyOf?_compat (es := es) T (fl := fl) hr
    have hfr := isFnPtr_compat hr
    cases r <;> cases r' <;> simp_all [C.tyCompat]

/-! ### Across units, through a relation of composite entries (`C.tyCompatIn`)

Across units an enumerated type is compatible with its compatible integer
type (C17 6.7.2.2p4). A signature of the slice holds no enumerated type
(`Slice.sigPart?` and `Typed.sigTyOk` refuse one at any depth, until
docs/design/ENUMS.md E3-ii; `sigStyOf?` itself refuses only a bare
`.enum`, giving `.ptr` for `enum E *`), so a
type of a signature (`sigStyOf?` some) is compared with one read in its
unit's table (`styOfK?`, an enumerated type lowered as its compatible
integer type). -/

theorem tyCompatIn_void_left {R : Nat → Nat → Bool} {E : C.EnumCmp} {t : CType} (h : C.tyCompatIn R E .void t = true) : t = .void := by
  cases t <;> simp_all [C.tyCompatIn]

theorem tyCompatIn_void_right {R : Nat → Nat → Bool} {E : C.EnumCmp} {t : CType} (h : C.tyCompatIn R E t .void = true) : t = .void := by
  cases t <;> simp_all [C.tyCompatIn]

/-- The lowered type of `t` read with the compatible integer types `K` of
its unit's enumerated types: an enumerated type's is its compatible
type's (C17 6.7.2.2p4); any other type's is `styOf?`. -/
def styOfK? (es : Array EnumInfo) (T : Target) (K : Nat → Option IntKind) (c : CType) (fl : Bool := false) : Option Sty :=
  match c with
  | .enum e => (K e).bind fun k => styOf? es T (.int k) fl
  | t => styOf? es T t fl

@[simp] theorem sigStyOf?_enum {es : Array EnumInfo} {T : Target} {fl : Bool} {e : Nat} :
    sigStyOf? es T (.enum e) fl = none := rfl

theorem sigStyOf?_notEnum {es : Array EnumInfo} {T : Target} {fl : Bool} {c : CType} (h : ∀ e, c ≠ .enum e) :
    sigStyOf? es T c fl = styOf? es T c fl := by
  cases c <;> first | exact absurd rfl (h _) | rfl

/-- A parameter or result type lowers as `styOf?` does, and is not an
enumerated type (`sigStyOf?`). -/
theorem sigStyOf?_some {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (h : sigStyOf? es T t fl = some s) : styOf? es T t fl = some s ∧ ∀ e, t ≠ .enum e := by
  cases t <;> simp only [sigStyOf?] at h <;> first | cases h | exact ⟨h, fun _ => nofun⟩

/-- `styOf?` at a type that is not enumerated is `sigStyOf?`. -/
theorem sigStyOf?_of_styOf? {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (h : styOf? es T t fl = some s) (hne : ∀ e, t ≠ .enum e) : sigStyOf? es T t fl = some s := by
  cases t <;> first | exact absurd rfl (hne _) | exact h

theorem styOfK?_of_styOf? {es : Array EnumInfo} {fl : Bool} (T : Target) (K : Nat → Option IntKind) {t : CType} {s : Sty} (h : sigStyOf? es T t fl = some s) :
    styOfK? es T K t fl = some s := by
  obtain ⟨h, hne⟩ := sigStyOf?_some h
  cases t <;> first | exact absurd rfl (hne _) | exact h

/-- **Compatible types lower alike**: a type of the slice and one
compatible with it, read in its unit's table. -/
theorem styOfK?_compatIn_right {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType} {s : Sty}
    (h : C.tyCompatIn R E t t' = true) (hs : sigStyOf? es T t fl = some s) : styOfK? es T E.right t' fl = some s := by
  replace hs := sigStyOf?_some hs
  obtain ⟨hs, hne⟩ := hs
  cases t <;> cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h
  all_goals first
    | (rename_i a b; cases a <;> cases b <;> first | exact hs | exact absurd h (by decide))
    | (rename_i k k'; obtain rfl := IntKind.eq_of_beq' h; exact hs)
    | (rename_i k b
       cases hb : E.right b <;> simp only [hb, Option.any_none, Option.any_some, Bool.false_eq_true] at h
       obtain rfl := IntKind.eq_of_beq' h
       simpa only [styOfK?, hb, Option.bind_some] using hs)
    | exact absurd rfl (hne _)
    | (cases fl <;> simp_all [styOf?])

theorem styOfK?_compatIn_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType} {s : Sty}
    (h : C.tyCompatIn R E t' t = true) (hs : sigStyOf? es T t fl = some s) : styOfK? es T E.left t' fl = some s := by
  replace hs := sigStyOf?_some hs
  obtain ⟨hs, hne⟩ := hs
  cases t <;> cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h
  all_goals first
    | (rename_i a b; cases a <;> cases b <;> first | exact hs | exact absurd h (by decide))
    | (rename_i k k'; obtain rfl := IntKind.eq_of_beq' h; exact hs)
    | (rename_i k b
       cases hb : E.left b <;> simp only [hb, Option.any_none, Option.any_some, Bool.false_eq_true] at h
       obtain rfl := IntKind.eq_of_beq' h
       simpa only [styOfK?, hb, Option.bind_some] using hs)
    | exact absurd rfl (hne _)
    | (cases fl <;> simp_all [styOf?])

/-- The signature of a prototyped function type read with the compatible
integer types `K` of its unit's enumerated types (`styOfK?`). -/
def sigOfK? (es : Array EnumInfo) (T : Target) (K : Nat → Option IntKind) (f : FunType) (fl : Bool := false) : Option Sig := do
  let ps ← f.params.mapM fun q => styOfK? es T K q.ty fl
  let fns := fnMarks f.params
  match f.ret.ty with
  | .void => pure { params := ps, ret := none, fnParams := fns }
  | t => pure { params := ps, ret := some (← styOfK? es T K t fl), fnParams := fns, fnRet := isFnPtr t }

/-- Compatible types are pointers to functions alike (`isFnPtr`): a
function type is compatible only with a function type. -/
theorem isFnPtr_compatIn {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType}
    (h : C.tyCompatIn R E t t' = true) : isFnPtr t = isFnPtr t' := by
  cases t <;> cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h <;> try rfl
  rename_i a b
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [C.qtCompatIn, Bool.and_eq_true] at h
  cases ta <;> cases tb <;> simp_all [isFnPtr, C.tyCompatIn]

theorem map_isFnPtr_compatIn {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    ∀ {ps ps' : List QualType}, C.paramsCompatIn R E ps ps' = true →
      fnMarks ps = fnMarks ps'
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', hc => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at hc
    have := map_isFnPtr_compatIn hc.2
    simp only [fnMarks, List.map_cons] at this ⊢
    exact (congrArg (· :: _) (isFnPtr_compatIn hc.1 : isFnPtr _ = _)).trans (congrArg _ this)
  | [], _ :: _, hc => by simp [C.paramsCompatIn] at hc
  | _ :: _, [], hc => by cases ‹QualType› <;> simp [C.paramsCompatIn] at hc

theorem mapM_styOfK?_of_styOf? {es : Array EnumInfo} {fl : Bool} (T : Target) (K : Nat → Option IntKind) :
    ∀ {ps : List QualType} {ss : List Sty}, ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss →
      ps.mapM (fun q => styOfK? es T K q.ty fl) = some ss
  | [], _, h => h
  | q :: qs, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOfK?_of_styOf? T K hs, ss', mapM_styOfK?_of_styOf? T K hss, rfl⟩

theorem mapM_styOfK?_compatIn_right {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    ∀ {ps ps' : List QualType} {ss : List Sty}, C.paramsCompatIn R E ps ps' = true →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss → ps'.mapM (fun q => styOfK? es T E.right q.ty fl) = some ss
  | [], [], _, _, h => h
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', ss, hc, h => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at hc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, QualType.ty] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOfK?_compatIn_right T hc.1 hs, ss', mapM_styOfK?_compatIn_right T hc.2 hss, rfl⟩
  | [], _ :: _, _, hc, _ => by simp [C.paramsCompatIn] at hc
  | _ :: _, [], _, hc, _ => by cases ‹QualType› <;> simp [C.paramsCompatIn] at hc

theorem mapM_styOfK?_compatIn_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    ∀ {ps ps' : List QualType} {ss : List Sty}, C.paramsCompatIn R E ps' ps = true →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss → ps'.mapM (fun q => styOfK? es T E.left q.ty fl) = some ss
  | [], [], _, _, h => h
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', ss, hc, h => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at hc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, QualType.ty] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOfK?_compatIn_left T hc.1 hs, ss', mapM_styOfK?_compatIn_left T hc.2 hss, rfl⟩
  | [], _ :: _, _, hc, _ => by cases ‹QualType› <;> simp [C.paramsCompatIn] at hc
  | _ :: _, [], _, hc, _ => by simp [C.paramsCompatIn] at hc

theorem sigOfK?_of_sigOf? {es : Array EnumInfo} {fl : Bool} (T : Target) (K : Nat → Option IntKind) {f : FunType} {s : Sig}
    (h : sigOf? es T f fl = some s) : sigOfK? es T K f fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ss, hss, h⟩ := h
  refine ⟨ss, mapM_styOfK?_of_styOf? T K hss, ?_⟩
  cases r <;> (try dsimp only [sigStyOf?] at h) <;> cases fl <;> simp_all [styOfK?, styOf?]

/-- **Compatible prototyped function types have the same signature**: one
of the slice, and one compatible with it, read in its unit's table. -/
theorem sigOfK?_compatIn_right {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (h : C.funCompatIn R E f g = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s : Sig}
    (hs : sigOf? es T f fl = some s) : sigOfK? es T E.right g fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hs ⊢
  obtain ⟨ss, hss, hs⟩ := hs
  refine ⟨ss, mapM_styOfK?_compatIn_right T hps hss, ?_⟩
  rw [← map_isFnPtr_compatIn hps]
  generalize fnMarks ps = fns at hs ⊢
  by_cases hv : r = .void
  · subst hv; rw [tyCompatIn_void_left hr]; exact hs
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompatIn_void_right hr)
    have e1 : ∀ x, (match r with
        | .void => (pure { params := ss, ret := none, fnParams := fns } : Option Sig)
        | t => do pure { params := ss, ret := some (← sigStyOf? es T t fl), fnParams := fns, fnRet := isFnPtr t }) = some x →
        ∃ y, sigStyOf? es T r fl = some y ∧ x = { params := ss, ret := some y, fnParams := fns, fnRet := isFnPtr r } := by
      intro x hx; cases r <;> first | exact absurd rfl hv | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩)
    obtain ⟨y, hy, rfl⟩ := e1 s hs
    have hy' := styOfK?_compatIn_right T hr hy
    have hfr := isFnPtr_compatIn hr
    cases r' <;> first | exact absurd rfl hv' | simp_all

theorem sigOfK?_compatIn_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (h : C.funCompatIn R E g f = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s : Sig}
    (hs : sigOf? es T f fl = some s) : sigOfK? es T E.left g fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hs ⊢
  obtain ⟨ss, hss, hs⟩ := hs
  refine ⟨ss, mapM_styOfK?_compatIn_left T hps hss, ?_⟩
  rw [← (map_isFnPtr_compatIn hps).symm]
  generalize fnMarks ps = fns at hs ⊢
  by_cases hv : r = .void
  · subst hv; rw [tyCompatIn_void_right hr]; exact hs
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompatIn_void_left hr)
    have e1 : ∀ x, (match r with
        | .void => (pure { params := ss, ret := none, fnParams := fns } : Option Sig)
        | t => do pure { params := ss, ret := some (← sigStyOf? es T t fl), fnParams := fns, fnRet := isFnPtr t }) = some x →
        ∃ y, sigStyOf? es T r fl = some y ∧ x = { params := ss, ret := some y, fnParams := fns, fnRet := isFnPtr r } := by
      intro x hx; cases r <;> first | exact absurd rfl hv | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩)
    obtain ⟨y, hy, rfl⟩ := e1 s hs
    have hy' := styOfK?_compatIn_left T hr hy
    have hfr := (isFnPtr_compatIn hr).symm
    cases r' <;> first | exact absurd rfl hv' | simp_all

/-- Two compatible prototyped function types of the slice have the same
signature. -/
theorem sigOf?_compatIn {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (h : C.funCompatIn R E f g = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s s' : Sig}
    (hs : sigOf? es T f fl = some s) (hs' : sigOf? es T g fl = some s') : s = s' := by
  have := (sigOfK?_compatIn_right T h hf hg hs).symm.trans (sigOfK?_of_sigOf? T _ hs')
  exact Option.some.inj this

/-- Compatible prototyped function types are both variadic or neither
(C17 6.7.6.3p15). -/
theorem funCompatIn_variadic {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType} (h : C.funCompatIn R E f g = true)
    (hf : f.prototyped = true) (hg : g.prototyped = true) : f.variadic = g.variadic := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompatIn, Bool.and_eq_true, ite_true, Bool.true_and, beq_iff_eq] at h
  exact h.2.1

/-- Compatible prototyped function types (within a unit) are both
variadic or neither (C17 6.7.6.3p15). -/
theorem funCompat_variadic {f g : FunType} (h : C.funCompat f g = true)
    (hf : f.prototyped = true) (hg : g.prototyped = true) : f.variadic = g.variadic := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompat, Bool.and_eq_true, ite_true, Bool.true_and, beq_iff_eq] at h
  exact h.2.1

/-- A prototyped function type compatible with one that is not variadic
is not variadic (C17 6.7.6.3p15). -/
theorem compatTy_fun_not_variadic {L : C.Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) (hf : f.variadic = false) (hg : g.prototyped = true) :
    g.variadic = false := by
  obtain ⟨R, -, -, h⟩ := h
  simp only [C.tyCompatIn] at h
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped, FunType.variadic] at hf hg ⊢
  subst hf hg
  cases p <;> simp_all [C.funCompatIn]

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, zs, hzs, rfl⟩ := h
    simp [mapM_length hzs]

/-- A lowered signature has a mark for every parameter (`Sig.fnParams`). -/
theorem sigOf?_marks_length {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s) :
    s.fnParams.length = s.params.length := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; simp [fnMarks, mapM_length hm]
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h; simp [fnMarks, mapM_length hm]

/-- **The signature of a call starts with its type's** (`Slice.callType`):
the call's signature has the parameters of `sigOf? T fty` first (for a
variadic `fty`, the trailing arguments after them), and its result,
with their marks of pointers to functions. -/
theorem sigOf?_callType {es : Array EnumInfo} {fl : Bool} {T : Target} {fty : FunType} {args : Array Expr} {sig : Sig}
    (h : sigOf? es T (Frontend.Slice.callType fty args) fl = some sig) :
    ∃ s, sigOf? es T fty fl = some s ∧ s.params <+: sig.params ∧ s.ret = sig.ret ∧
      s.fnParams = sig.fnParams.take s.params.length ∧ s.fnRet = sig.fnRet := by
  suffices h' : ∃ s, sigOf? es T fty fl = some s ∧ s.params <+: sig.params ∧ s.ret = sig.ret ∧
      s.fnParams <+: sig.fnParams ∧ s.fnRet = sig.fnRet by
    obtain ⟨s, hs, hp, hr, hf, hfr⟩ := h'
    exact ⟨s, hs, hp, hr, by rw [← sigOf?_marks_length hs]; exact List.prefix_iff_eq_take.1 hf, hfr⟩
  by_cases hc : (fty.variadic || !fty.prototyped) = true
  · obtain ⟨r, ps, v, p⟩ := fty
    simp only [Frontend.Slice.callType, hc, ite_true, FunType.params, FunType.ret] at h
    simp only [sigOf?, FunType.params, FunType.ret, List.mapM_append] at h ⊢
    generalize ((args.toList.drop ps.length).map (·.ty)).mapM (fun q => sigStyOf? es T q.ty fl) = e at h
    cases h1 : ps.mapM (fun q => sigStyOf? es T q.ty fl) with
    | none => simp [h1] at h
    | some xs =>
      cases e with
      | none => simp [h1] at h
      | some ys =>
        simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h ⊢
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨_, rfl, List.prefix_append _ _, rfl, by simp [fnMarks], rfl⟩
        · cases h3 : sigStyOf? es T r.ty fl with
          | none => simp [h3] at h
          | some y =>
            simp only [h3, Option.bind_some, Option.some.injEq] at h ⊢
            subst h
            exact ⟨_, rfl, List.prefix_append _ _, rfl, by simp [fnMarks], rfl⟩
  · have e : Frontend.Slice.callType fty args = fty := by
      simp only [Frontend.Slice.callType]; rw [if_neg hc]
    rw [e] at h
    exact ⟨sig, h, List.prefix_refl _, rfl, List.prefix_refl _, rfl⟩

/-- The function type of `f`'s result alone: no parameter, not
variadic, prototyped (`T (void)`). -/
def retOnly (f : FunType) : FunType := .mk f.ret [] false true

/-- Compatible function types have compatible results (C17 6.7.6.3p15),
so their results alone are compatible function types. -/
theorem funCompatIn_retOnly {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (h : C.funCompatIn R E f g = true) : C.funCompatIn R E (retOnly f) (retOnly g) = true := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [C.funCompatIn, Bool.and_eq_true] at h
  simp only [retOnly, FunType.ret, C.funCompatIn, h.1, Bool.and_self, ite_true, beq_self_eq_true,
    C.paramsCompatIn]

/-- `funCompatIn_retOnly` within a unit (`C.funCompat`). -/
theorem funCompat_retOnly {f g : FunType} (h : C.funCompat f g = true) :
    C.funCompat (retOnly f) (retOnly g) = true := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [C.funCompat, Bool.and_eq_true] at h
  simp only [retOnly, FunType.ret, C.funCompat, h.1, Bool.and_self, ite_true, beq_self_eq_true, C.paramsCompat]

theorem sigOfK?_retOnly {es : Array EnumInfo} {fl : Bool} (T : Target) (K : Nat → Option IntKind) {f : FunType} {s : Sig}
    (h : sigOfK? es T K f fl = some s) :
    sigOfK? es T K (retOnly f) fl = some { params := [], ret := s.ret, fnParams := [], fnRet := s.fnRet } := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  simp only [sigOfK?, retOnly, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff, List.mapM_nil, Option.pure_def, Option.bind_some] at h ⊢
  obtain ⟨ss, -, h⟩ := h
  by_cases hv : r = .void
  · subst hv; cases h; rfl
  · have key : ∀ (ps' : List Sty) (fm : List Bool), (match r with
        | .void => (some { params := ps', ret := none, fnParams := fm } : Option Sig)
        | t => (styOfK? es T K t fl).bind fun y => some { params := ps', ret := some y, fnParams := fm, fnRet := isFnPtr t }) =
        (styOfK? es T K r fl).bind fun y => some { params := ps', ret := some y, fnParams := fm, fnRet := isFnPtr r } := by
      intro ps' fm; cases r <;> first | exact absurd rfl hv | rfl
    rw [key] at h ⊢
    cases hy : styOfK? es T K r fl with
    | none => simp [hy] at h
    | some y => simp only [hy, Option.bind_some, Option.some.injEq] at h ⊢; subst h; rfl

/-- `sigOfK?_retOnly` for `sigOf?`: a type's result alone lowers to its
signature's result and result mark, with no parameter. -/
theorem sigOf?_retOnly {es : Array EnumInfo} {fl : Bool} (T : Target) {f : FunType} {s : Sig} (h : sigOf? es T f fl = some s) :
    sigOf? es T (retOnly f) fl = some { params := [], ret := s.ret, fnParams := [], fnRet := s.fnRet } := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  simp only [sigOf?, retOnly, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff, List.mapM_nil, Option.pure_def, Option.bind_some] at h ⊢
  obtain ⟨ss, -, h⟩ := h
  cases r <;> first
    | (cases h; rfl)
    | (simp only [Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
       obtain ⟨y, hy, rfl⟩ := h
       exact ⟨y, hy, rfl⟩)

/-- `sigOf?` reads no prototype or ellipsis: a type with no parameters
lowers as its result alone does. -/
theorem sigOf?_retOnly_of_nil {es : Array EnumInfo} {fl : Bool} (T : Target) {f : FunType} (h : f.params = []) :
    sigOf? es T f fl = sigOf? es T (retOnly f) fl := by
  obtain ⟨r, ps, v, p⟩ := f
  simp only [FunType.params] at h; subst h; rfl

/-- A prototyped type `t` checked against a call through `fty` without a
prototype, passing no argument (`C.ExtTypeOK`: compatible, and the
arguments agree with `t`'s parameters, C17 6.5.2.2p6): `t` has no
parameter and is not variadic, so it is its result alone. -/
theorem retOnly_of_noArg {R : Nat → Nat → Bool} {E : C.EnumCmp} {T : Target} {compat : CType → CType → Prop}
    {exc : Bool} {vs : List C.Val} {t fty : FunType} (h : C.funCompatIn R E t fty = true) (htp : t.prototyped = true)
    (hfp : fty.prototyped = false) (hargs : C.ArgsOK T compat exc t.variadic [] (t.params.map (·.ty.nonAtomic)) vs) :
    retOnly t = t := by
  obtain ⟨r, ps, v, p⟩ := t
  obtain ⟨r', ps', v', p'⟩ := fty
  simp only [FunType.prototyped] at htp hfp
  subst htp hfp
  simp only [C.funCompatIn, Bool.and_eq_true, ite_true, Bool.true_and, Bool.false_eq_true,
    ite_false, Bool.not_eq_true'] at h
  have hps : ps = [] := by
    simp only [FunType.params, FunType.variadic] at hargs
    generalize hq : ps.map (fun x => x.ty.nonAtomic) = qs at hargs
    cases hargs with
    | nil => exact List.map_eq_nil_iff.1 hq
    | extra => exact List.map_eq_nil_iff.1 hq
  subst hps
  rw [h.2.1]; rfl

/-- **C's check of an external call gives `Lc`'s** (`Lc.ExtSigOK`): if the
C call of the environment's function `sym` through the type `fty`,
prototyped or (`T f();`, `Slice.unprotoDeclOk`) without a prototype and
with no argument, is checked against the definition type `t`
(`C.ExtCallOK`), then
its signature `sig` (`sigOf? T (callType fty args)`) agrees with every
`Lc` declaration (`Lc.DeclSigOK`: equal, or, for a variadic one, its
result and result mark, its parameters as a prefix and its marks the
call's at those parameters) of `sym` lowered from a C declaration of
`sym` that is prototyped or has no parameter list (the lowering's fact
`hd`; one without a prototype is lowered as a variadic declaration with
no named parameters, `Lower.declVariadic`). The declaration is
compatible with `t` (`ExtDefOK`, C17 6.2.7p2), and `t` with `fty`
(`ExtTypeOK`, 6.5.2.2p9); `t` is prototyped (`ExtDefOK`). A call
without a prototype passing no argument fixes `t` to have no parameter
(`ArgsOK`, 6.5.2.2p6) and no ellipsis (`t`'s compatibility with the
call's type without a prototype, 6.7.6.3p15), so `t` is its result alone
(`retOnly`), which the call's type is too (`Slice.callType_noArg`). A
declaration without a prototype fixes only the result, which is `t`'s
(`funCompatIn_retOnly`). `t` itself need not lower (`sigOf?`):
the environment's `void take(enum E)` is compatible with a lowered
`void take(unsigned)` (6.7.2.2p4), and `sigOf?` has no enum parameter.
The proof goes through `sigOfK?` instead, which reads `t`'s enumerated
types through its home unit's table as their compatible integer types:
a prototyped declaration's signature and `fty`'s equal `t`'s `sigOfK?`
signature, so they are one; a declaration without a prototype agrees
with the call's signature on the result, all it fixes. -/
theorem extSigOK_of_extCallOK {es : Array EnumInfo} {fl : Bool} {L : C.Linked} {E : C.EnvSpec} {m : C.Mem} {u : Nat} {sym : String}
    {fty : FunType} {argTys : List CType} {vs : List C.Val} {h' : Nat} {t : FunType} {knr : Bool} (T : Target)
    (h : C.ExtCallOK L E m u sym fty argTys vs h' t knr) {args : Array Expr} {sig : Sig}
    (hp : fty.prototyped = true ∨ (fty.prototyped = false ∧ fty.params = [] ∧ argTys = [] ∧ args = #[]))
    (hsig : sigOf? es T (Frontend.Slice.callType fty args) fl = some { sig with vaTys := [], va := false })
    (hvt : (fty.prototyped = true → fty.variadic = false) → sig.vaTys = [])
    (hvb : (fty.prototyped = true → fty.variadic = false) → sig.va = false)
    (decls : List (List Lc.FuncDecl))
    (hd : ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ L.funDecls ⟨none, sym⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
        sigOf? es T x.2.type fl = some d.sig ∧ d.variadic = declVariadic x.2.type) :
    Lc.ExtSigOK decls sym sig := by
  intro ds hds d hdm hname
  obtain ⟨x, hx, hxp, hxs, hxv⟩ := hd ds hds d hdm hname
  obtain ⟨⟨-, htp, -, -, hdecl⟩, -, ⟨hcall, hta⟩⟩ := h
  obtain ⟨R₁, -, -, h1⟩ := hdecl x hx
  obtain ⟨R₂, -, -, h2⟩ := hcall
  simp only [C.tyCompatIn] at h1 h2
  -- `s`: `t`'s signature (read in its home's table), which starts the
  -- call's, and is the call's when `t` is not variadic.
  obtain ⟨s, e2, hpre, hret, hfpre, hfret, hfull⟩ :
      ∃ s, sigOfK? es T (L.enumRel h' u).left t fl = some s ∧ s.params <+: sig.params ∧ s.ret = sig.ret ∧
        s.fnParams = sig.fnParams.take s.params.length ∧ s.fnRet = sig.fnRet ∧ (t.variadic = false → s = sig) := by
    rcases hp with hp | ⟨hfp, hfn, hat, ha⟩
    · obtain ⟨s, hs, hpre, hret, hfpre, hfret⟩ := sigOf?_callType hsig
      have e2 := sigOfK?_compatIn_left T h2 hp htp hs
      refine ⟨s, e2, hpre, hret, hfpre, hfret, fun htv => ?_⟩
      have hfv : fty.variadic = false := (funCompatIn_variadic h2 htp hp).symm.trans htv
      rw [Frontend.Slice.callType_of_not_variadic hfv hp, hs] at hsig
      have hv := hvt fun _ => hfv
      have hb := hvb fun _ => hfv
      have e := Option.some.inj hsig
      rw [e]; cases sig; simp only at hv hb; subst hv hb; rfl
    · subst hat
      have hv := hvt fun h => by rw [hfp] at h; cases h
      have hb := hvb fun h => by rw [hfp] at h; cases h
      have hsig' : { sig with vaTys := [], va := false } = sig := by cases sig; simp only at hv hb; subst hv hb; rfl
      rw [hsig'] at hsig
      have hrt := retOnly_of_noArg h2 htp hfp (hta htp)
      rw [Frontend.Slice.callType_noArg hfp hfn ha] at hsig
      have h2' := funCompatIn_retOnly h2
      rw [hrt] at h2'
      have e2 := sigOfK?_compatIn_left T h2' rfl htp hsig
      have hnil : sig.params = [] := by
        have := sigOf?_marks_length hsig
        simp only [sigOf?, FunType.params, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hsig
        split at hsig
        · cases hsig; rfl
        · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hsig
          obtain ⟨_, -, rfl⟩ := hsig; rfl
      have hfnil : sig.fnParams = [] := by
        have := sigOf?_marks_length hsig; rw [hnil] at this; exact List.eq_nil_of_length_eq_zero this
      exact ⟨sig, e2, List.prefix_refl _, rfl, by rw [hnil, hfnil]; rfl, rfl, fun _ => rfl⟩
  unfold Lc.DeclSigOK
  by_cases hxp' : x.2.type.prototyped = true
  · -- A prototyped declaration: compatible with `t`, so of `t`'s
    -- signature, and variadic exactly when `t` is.
    have e1 := sigOfK?_compatIn_right T h1 hxp' htp hxs
    have hds : d.sig = s := Option.some.inj (e1.symm.trans e2)
    have hvar : d.variadic = t.variadic := by
      rw [hxv, declVariadic, hxp', funCompatIn_variadic h1 hxp' htp]; simp
    cases htv : t.variadic
    · rw [hvar, htv]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hds.trans (hfull htv)
    · rw [hvar, htv]
      exact ⟨hds ▸ hpre, hds ▸ hret, hds ▸ hfpre, hds ▸ hfret⟩
  · -- A declaration without a prototype, so with no parameter list:
    -- lowered with no named parameter, as a variadic one, of `t`'s result.
    have hxn : x.2.type.params = [] := hxp.resolve_left hxp'
    have hxs' := hxs
    rw [sigOf?_retOnly_of_nil T hxn] at hxs'
    have e1 := sigOfK?_compatIn_right T (funCompatIn_retOnly h1) rfl rfl hxs'
    have e2' := sigOfK?_retOnly T _ e2
    have hds : d.sig = { params := [], ret := s.ret, fnParams := [], fnRet := s.fnRet } :=
      Option.some.inj (e1.symm.trans e2')
    have hvar : d.variadic = true := by
      rw [hxv, declVariadic]; simp only [Bool.not_eq_true] at hxp'; simp [hxp']
    simp only [hvar, ↓reduceIte, hds]
    exact ⟨List.nil_prefix, hret, by simp, hfret⟩


/-! ### A call without a prototype at pointer arguments (fn-ptr F3e)

A call through a pointer to a function type without a prototype passes
its arguments at their own types (`Slice.callType`), and the slice takes
only pointers to object types or to `void` there
(`Slice.unprotoIndirectOk`). C's check of the arguments against the
callee's parameters (`C.ArgsOK`: compatible, or, for an old-style
definition, `C.ArgExc`'s character and `void` pointers) then makes each
parameter such a pointer too, so the two signatures agree
(`sigOfK?_ptrs`). -/

/-- A pointer, not to a function. -/
def PtrObj (c : CType) : Prop := (∃ x, c = .pointer x) ∧ isFnPtr c = false

theorem PtrObj.styOf {es : Array EnumInfo} {T : Target} {fl : Bool} {c : CType} (h : PtrObj c) : sigStyOf? es T c fl = some .ptr := by
  obtain ⟨⟨x, rfl⟩, -⟩ := h
  cases fl <;> rfl

theorem ptrObj_of_compatIn {R : Nat → Nat → Bool} {E : C.EnumCmp} {a p : CType} (hc : C.tyCompatIn R E a p = true)
    (ha : PtrObj a) : PtrObj p := by
  have hf := isFnPtr_compatIn hc
  obtain ⟨⟨x, rfl⟩, hx⟩ := ha
  cases p <;> simp only [C.tyCompatIn, Bool.false_eq_true] at hc
  exact ⟨⟨_, rfl⟩, hf.symm.trans hx⟩

theorem ptrObj_of_argExc {T : Target} {a p : CType} {v : C.Val} (h : C.ArgExc T a p v) (ha : PtrObj a) :
    PtrObj p := by
  obtain ⟨⟨x, rfl⟩, -⟩ := ha
  rcases h with ⟨k, k', x', (⟨h1, -⟩ | ⟨h1, -⟩), -⟩ | ⟨-, hp⟩
  · cases h1
  · cases h1
  · cases p with
    | pointer y =>
      obtain ⟨t, q, w⟩ := y
      refine ⟨⟨_, rfl⟩, ?_⟩
      cases t <;> simp_all [C.charOrVoidPtr, isFnPtr]
    | _ => simp [C.charOrVoidPtr] at hp

/-- C's check of a call's arguments, pointers to object types or to
`void`, against parameters that take no trailing arguments: as many
parameters, each such a pointer too. -/
theorem argsOK_ptrObj {T : Target} {L : C.Linked} {u₁ u₂ : Nat} {exc : Bool} :
    ∀ {as ps : List CType} {vs : List C.Val}, C.ArgsOK T (L.CompatTy u₁ u₂) exc false as ps vs →
      (∀ a ∈ as, PtrObj a) → as.length = ps.length ∧ ∀ p ∈ ps, PtrObj p
  | _, _, _, .nil, _ => ⟨rfl, by simp⟩
  | _, _, _, .extra h, _ => by cases h
  | a :: as, p :: ps, v :: vs, .cons hc hs, ha => by
    obtain ⟨hl, hp⟩ := argsOK_ptrObj hs (fun a' h' => ha a' (List.mem_cons_of_mem _ h'))
    have ha0 := ha a (List.mem_cons_self ..)
    have hp0 : PtrObj p := by
      rcases hc with ⟨R, -, -, hc⟩ | ⟨-, hc⟩
      · exact ptrObj_of_compatIn hc ha0
      · exact ptrObj_of_argExc hc ha0
    refine ⟨by simp [hl], fun p' h' => ?_⟩
    rcases List.mem_cons.1 h' with rfl | h'
    · exact hp0
    · exact hp p' h'

theorem mapM_const {α β : Type} {f : α → Option β} {c : β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some c) → l.mapM f = some (List.replicate l.length c)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x (List.mem_cons_self ..), mapM_const (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem fnMarks_ptrObj {ps : List QualType} (h : ∀ q ∈ ps, PtrObj q.ty) :
    fnMarks ps = List.replicate ps.length false := by
  refine List.eq_replicate_iff.2 ⟨by simp [fnMarks], fun b hb => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  exact (h q hq).2

/-- **Two function types whose parameters are all pointers to object
types or to `void`**, as many of them, with compatible results, have the
same signature, the left one read through its unit's table. -/
theorem sigOfK?_ptrs {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t g : FunType}
    (hr : C.tyCompatIn R E t.ret.ty g.ret.ty = true) (hlen : t.params.length = g.params.length)
    (ht : ∀ q ∈ t.params, PtrObj q.ty) (hg : ∀ q ∈ g.params, PtrObj q.ty) {s : Sig}
    (hs : sigOf? es T g fl = some s) : sigOfK? es T E.left t fl = some s := by
  have h1 : t.params.mapM (fun q => styOfK? es T E.left q.ty fl) = some (List.replicate t.params.length .ptr) :=
    mapM_const fun q hq => styOfK?_of_styOf? T _ (ht q hq).styOf
  have h2 : g.params.mapM (fun q => sigStyOf? es T q.ty fl) = some (List.replicate g.params.length .ptr) :=
    mapM_const fun q hq => (hg q hq).styOf
  have hm := (fnMarks_ptrObj ht).trans ((congrArg (List.replicate · false) hlen).trans (fnMarks_ptrObj hg).symm)
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := t
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.params, FunType.ret, QualType.ty] at h1 h2 hm hlen hr
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind, h1, h2, hm, hlen,
    Option.bind_some] at hs ⊢
  generalize fnMarks ps' = fns at hs ⊢
  generalize List.replicate ps'.length Sty.ptr = ss at hs ⊢
  by_cases hv : r = .void
  · subst hv; rw [tyCompatIn_void_left hr] at hs; exact hs
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompatIn_void_right hr)
    have e1 : ∀ x, (match r' with
        | .void => (pure { params := ss, ret := none, fnParams := fns } : Option Sig)
        | t => do pure { params := ss, ret := some (← sigStyOf? es T t fl), fnParams := fns, fnRet := isFnPtr t }) = some x →
        ∃ y, sigStyOf? es T r' fl = some y ∧ x = { params := ss, ret := some y, fnParams := fns, fnRet := isFnPtr r' } := by
      intro x hx; cases r' <;> first | exact absurd rfl hv' | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩)
    obtain ⟨y, hy, rfl⟩ := e1 s hs
    have hy' := styOfK?_compatIn_left T hr hy
    have hfr := isFnPtr_compatIn hr
    cases r <;> first | exact absurd rfl hv | simp_all

/-- A type that lowers through its unit's table is not atomic. -/
theorem nonAtomic_of_styOfK? {es : Array EnumInfo} {T : Target} {K : Nat → Option IntKind} {fl : Bool} {c : CType}
    (h : (styOfK? es T K c fl).isSome = true) : c.nonAtomic = c := by
  cases c <;> first | rfl | (cases fl <;> simp [styOfK?, styOf?] at h)


theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ x ∈ l, (f x).isSome = true
  | [], _, _, _, hx => by cases hx
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some bs =>
        rcases List.mem_cons.1 hy with rfl | hy
        · simp [hx]
        · exact mapM_some_mem hxs y hy

/-- **C's check of an external call without a prototype gives `Lc`'s**
(fn-ptr F3e): through a pointer to a function type without a prototype,
at arguments that are pointers to object types or to `void`
(`Slice.unprotoIndirectOk`), against the definition type `t`
(`C.ExtCallOK`: its parameters then such pointers, `argsOK_ptrObj`). -/
theorem extSigOK_of_extCallOK_ptr {es : Array EnumInfo} {fl : Bool} {L : C.Linked} {E : C.EnvSpec} {m : C.Mem} {u : Nat} {sym : String}
    {fty : FunType} {args : Array Expr} {vs : List C.Val} {h' : Nat} {t : FunType} {knr : Bool} (T : Target)
    (h : C.ExtCallOK L E m u sym fty (args.toList.map (·.ty.ty)) vs h' t knr) (hpro : fty.prototyped = false)
    (hp0 : fty.params = []) (hfv : fty.variadic = false) (hpa : ∀ a ∈ args.toList, PtrObj a.ty.ty)
    {sig : Sig} (hsig : sigOf? es T (Frontend.Slice.callType fty args) fl = some { sig with vaTys := [], va := false })
    (hvt : fty.variadic = false → sig.vaTys = []) (hvb : fty.variadic = false → sig.va = false)
    (decls : List (List Lc.FuncDecl))
    (hd : ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ L.funDecls ⟨none, sym⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
        sigOf? es T x.2.type fl = some d.sig ∧ d.variadic = declVariadic x.2.type) :
    Lc.ExtSigOK decls sym sig := by
  intro ds hds d hdm hname
  obtain ⟨x, hx, hxp, hxs, hxv⟩ := hd ds hds d hdm hname
  obtain ⟨⟨-, htp, -, -, hdecl⟩, -, ⟨hcall, hargs⟩⟩ := h
  obtain ⟨R₁, -, -, h1⟩ := hdecl x hx
  obtain ⟨R₂, -, -, h2⟩ := hcall
  simp only [C.tyCompatIn] at h1 h2
  by_cases hxq : x.2.type.prototyped = false
  · have hxp' : ¬ x.2.type.prototyped = true := by simp [hxq]
    -- A declaration without a prototype, so with no parameter list
    -- (`T f();`, `Slice.unprotoDeclOk`): lowered with no named
    -- parameter, as a variadic one, it fixes only the result, which is
    -- `t`'s and so the call's (C17 6.7.6.3p15).
    have hxn : x.2.type.params = [] := hxp.resolve_left hxp'
    have hxs' := hxs
    rw [sigOf?_retOnly_of_nil T hxn] at hxs'
    have e1 := sigOfK?_compatIn_right T (funCompatIn_retOnly h1) rfl rfl hxs'
    have hro := sigOf?_retOnly T hsig
    have hcr : retOnly (Frontend.Slice.callType fty args) = retOnly fty := by
      simp only [retOnly, Frontend.Slice.callType]; split <;> rfl
    rw [hcr] at hro
    have e2 := sigOfK?_compatIn_left T (funCompatIn_retOnly h2) rfl rfl hro
    have hds := Option.some.inj (e1.symm.trans e2)
    have hvar : d.variadic = true := by
      rw [hxv, declVariadic]; simp only [Bool.not_eq_true] at hxp'; simp [hxp']
    unfold Lc.DeclSigOK
    simp only [hvar, ↓reduceIte, hds]
    exact ⟨List.nil_prefix, trivial, by simp, trivial⟩
  have hxp' : x.2.type.prototyped = true := by simpa using hxq
  have e1 := sigOfK?_compatIn_right T h1 hxp' htp hxs
  -- `t` has a prototype and `fty` none, so `t` is not variadic
  -- (C17 6.7.6.3p15).
  have htv : t.variadic = false := by
    revert h2 htp
    obtain ⟨r, ps, v, p⟩ := t
    obtain ⟨r', ps', v', p'⟩ := fty
    simp only [FunType.prototyped, FunType.variadic] at hpro ⊢
    subst hpro
    intro htp h2; subst htp
    simp only [C.funCompatIn, Bool.and_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true'] at h2
    exact h2.2.1
  have hargs' := hargs htp
  rw [htv, hpro, Bool.not_false, Bool.true_and] at hargs'
  obtain ⟨hl, hpi⟩ := argsOK_ptrObj hargs' (by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact hpa y hy)
  -- Each of `t`'s parameters lowers (`e1`), so it is not atomic, and it
  -- is such a pointer.
  have hts : ∀ q ∈ t.params, PtrObj q.ty := by
    intro q hq
    have hsm : (styOfK? es T (L.enumRel x.1 h').right q.ty fl).isSome = true := by
      cases hm : t.params.mapM (fun q => styOfK? es T (L.enumRel x.1 h').right q.ty fl) with
      | none => simp [sigOfK?, hm] at e1
      | some ys => exact mapM_some_mem hm q hq
    have := hpi _ (List.mem_map_of_mem (f := (·.ty.nonAtomic)) hq)
    rwa [nonAtomic_of_styOfK? hsm] at this
  have hct : (Frontend.Slice.callType fty args).params = args.toList.map (·.ty) := by
    simp only [Frontend.Slice.callType, hpro, hp0, Bool.not_false, Bool.or_true, ↓reduceIte, List.length_nil,
      List.drop_zero, List.nil_append]
    rfl
  have hlen : t.params.length = (Frontend.Slice.callType fty args).params.length := by
    simp only [List.length_map] at hl
    rw [hct, List.length_map, ← hl]
  have hr : C.tyCompatIn R₂ (L.enumRel h' u) t.ret.ty (Frontend.Slice.callType fty args).ret.ty = true := by
    rw [Frontend.Slice.callType_ret]
    revert h2
    obtain ⟨⟨tr, qr, wr⟩, ps, v, p⟩ := t
    obtain ⟨⟨tr', qr', wr'⟩, ps', v', p'⟩ := fty
    simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, FunType.ret, QualType.ty]
    exact fun h => h.1.2
  have e2 := sigOfK?_ptrs T hr hlen hts
    (by rw [hct]; intro q hq; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq; exact hpa a ha) hsig
  have hds : d.sig = { sig with vaTys := [], va := false } := Option.some.inj (e1.symm.trans e2)
  have hvar : d.variadic = false := by
    rw [hxv, declVariadic, hxp', funCompatIn_variadic h1 hxp' htp, htv]; rfl
  unfold Lc.DeclSigOK
  rw [hvar]
  have hv := hvt hfv
  have hb := hvb hfv
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hds]; cases sig; simp only at hv hb; subst hv hb; rfl

end VerifiedCC.Proof.Common
