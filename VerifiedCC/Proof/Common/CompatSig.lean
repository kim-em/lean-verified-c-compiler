/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Frontend.IntKindFacts
import VerifiedCC.Frontend.ElemFacts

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
Within one unit (`C.EnumCmp.within`, as `Typed.calleeCompat` compares a
direct call with its callee's declared type since docs/design/ENUMS.md
E3-ii) the same holds of `sigOf?` on both sides when the other type's
enumerated parameters and result are of the slice
(`sigOf?_compatWithin_left`). This holds at either flag `fl` of the floats slice (`styOf?` and `sigOf?` at `fl`): compatible floating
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

An enumerated type is compatible with its compatible integer type (C17
6.7.2.2p4), within a unit (`C.EnumCmp.within`) and across units. Since
docs/design/ENUMS.md E3-ii a signature of the slice may hold one, which
`sigStyOf?` lowers as its compatible integer type (`styOf?`,
`Slice.enumSliceKind?`). So a type of a signature (`sigStyOf?` some) is
compared with one read in its unit's table (`styOfK?`, an enumerated
type lowered as its compatible integer type), given that the table `E`
reads agrees with `styOf?`'s on the slice side's enumerated types
(`KindsAt`), that related entries have one compatible type when both are
complete (`RelKinds`: `C.enumMatch` asks it across units), and that the
other side's enumerated types at the top of its parameters and result
are complete (`TopComplete`: `C.byValComplete` asks it of a definition). -/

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

/-- The compatible integer types `K` agree with the slice kinds of the
table `es` (`Slice.enumSliceKind?`), the kinds `styOf?` lowers an
enumerated type of `es` at. -/
def KindsAt (es : Array EnumInfo) (K : Nat → Option IntKind) : Prop :=
  ∀ a k, Frontend.Slice.enumSliceKind? es a = some k → K a = some k

/-- A table's compatible integer types agree with its slice kinds. -/
theorem kindsAt_enumKind (es : Array EnumInfo) : KindsAt es (C.enumKind es) :=
  fun _ _ h => Frontend.Slice.enumSliceKind?_enumKind h

/-- Entries `E.rel` relates have one compatible integer type when both
are known: `a` of the slice side's table `es` (of slice kind `k`) and
`b` of the other side's (`E.right`, or `E.left` for `RelKindsL`). -/
def RelKindsR (es : Array EnumInfo) (E : C.EnumCmp) : Prop :=
  ∀ a b k k', Frontend.Slice.enumSliceKind? es a = some k → E.rel a b = true → E.right b = some k' → k' = k

def RelKindsL (es : Array EnumInfo) (E : C.EnumCmp) : Prop :=
  ∀ a b k k', Frontend.Slice.enumSliceKind? es b = some k → E.rel a b = true → E.left a = some k' → k' = k

/-- The type is not an enumerated type whose entry `K` has no compatible
type for (an incomplete one). -/
def TopComplete (K : Nat → Option IntKind) (t : CType) : Prop := ∀ b, t = .enum b → (K b).isSome = true

/-- Within one unit (`C.EnumCmp.within`), entries are related only to
themselves. -/
theorem relKindsR_within (es : Array EnumInfo) : RelKindsR es (C.EnumCmp.within es) := by
  intro a b k k' ha hr hb
  simp only [C.EnumCmp.within, beq_iff_eq] at hr hb; subst hr
  have := Frontend.Slice.enumSliceKind?_enumKind ha
  rw [this] at hb; exact (Option.some.inj hb).symm

theorem relKindsL_within (es : Array EnumInfo) : RelKindsL es (C.EnumCmp.within es) := by
  intro a b k k' hb hr ha
  simp only [C.EnumCmp.within, beq_iff_eq] at hr ha; subst hr
  have := Frontend.Slice.enumSliceKind?_enumKind hb
  rw [this] at ha; exact (Option.some.inj ha).symm

/-- An enumerated type of the slice lowers as its slice kind (its
compatible integer type). -/
theorem styOf?_enum {es : Array EnumInfo} {T : Target} {fl : Bool} {e : Nat} {k : IntKind}
    (h : Frontend.Slice.enumSliceKind? es e = some k) : styOf? es T (.enum e) fl = styOf? es T (.int k) fl := by
  have hb := Frontend.Slice.enumSliceKind?_ne_bool h
  have ho := Frontend.Slice.enumSliceKind?_ok h
  cases fl <;> simp only [styOf?, h, Option.bind_some] <;> (cases k <;> simp_all [Frontend.Slice.intKindOk])

/-- An enumerated type that lowers is of the slice (`Slice.enumSliceKind?`). -/
theorem styOf?_enum_some {es : Array EnumInfo} {T : Target} {fl : Bool} {e : Nat} {s : Sty}
    (h : styOf? es T (.enum e) fl = some s) : ∃ k, Frontend.Slice.enumSliceKind? es e = some k ∧ styOf? es T (.int k) fl = some s := by
  cases hk : Frontend.Slice.enumSliceKind? es e with
  | none => cases fl <;> simp [styOf?, hk] at h
  | some k => exact ⟨k, rfl, (styOf?_enum hk).symm.trans h⟩

theorem sigStyOf?_notEnum {es : Array EnumInfo} {T : Target} {fl : Bool} {c : CType} (_h : ∀ e, c ≠ .enum e) :
    sigStyOf? es T c fl = styOf? es T c fl := rfl

/-- A parameter or result type lowers as `styOf?` does (`sigStyOf?`). -/
theorem sigStyOf?_some {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (h : sigStyOf? es T t fl = some s) : styOf? es T t fl = some s := h

/-- `styOf?` is `sigStyOf?`. -/
theorem sigStyOf?_of_styOf? {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (h : styOf? es T t fl = some s) : sigStyOf? es T t fl = some s := h

theorem styOfK?_of_styOf? {es : Array EnumInfo} {fl : Bool} (T : Target) {K : Nat → Option IntKind} (hK : KindsAt es K)
    {t : CType} {s : Sty} (h : sigStyOf? es T t fl = some s) :
    styOfK? es T K t fl = some s := by
  cases t
  case enum e =>
    obtain ⟨k, hk, hs⟩ := styOf?_enum_some h
    simp only [styOfK?, hK _ _ hk, Option.bind_some]; exact hs
  all_goals exact h

/-- A lowered parameter or result type is complete (`TopComplete`), for
`K` agreeing with its table. -/
theorem topComplete_of_styOf? {es : Array EnumInfo} {fl : Bool} {T : Target} {K : Nat → Option IntKind} (hK : KindsAt es K)
    {t : CType} {s : Sty} (h : sigStyOf? es T t fl = some s) : TopComplete K t := by
  rintro b rfl
  obtain ⟨k, hk, -⟩ := styOf?_enum_some h
  simp [hK _ _ hk]

/-- **Compatible types lower alike**: a type of the slice and one
compatible with it, read in its unit's table. -/
theorem styOfK?_compatIn_right {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType} {s : Sty}
    (hK : KindsAt es E.left) (hR : RelKindsR es E) (hc : TopComplete E.right t')
    (h : C.tyCompatIn R E t t' = true) (hs : sigStyOf? es T t fl = some s) : styOfK? es T E.right t' fl = some s := by
  replace hs := sigStyOf?_some hs
  cases t
  case enum a =>
    obtain ⟨k, hk, hs⟩ := styOf?_enum_some hs
    cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h
    case int k' =>
      rw [hK _ _ hk] at h
      simp only [Option.any_some] at h
      obtain rfl := IntKind.eq_of_beq' h
      exact hs
    case enum b =>
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (hc b rfl)
      obtain rfl := hR a b k k' hk h hk'
      simp only [styOfK?, hk', Option.bind_some]; exact hs
  all_goals
    cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h
  all_goals first
    | (rename_i a b; cases a <;> cases b <;> first | exact hs | exact absurd h (by decide))
    | (rename_i k k'; obtain rfl := IntKind.eq_of_beq' h; exact hs)
    | (rename_i k b
       cases hb : E.right b <;> simp only [hb, Option.any_none, Option.any_some, Bool.false_eq_true] at h
       obtain rfl := IntKind.eq_of_beq' h
       simpa only [styOfK?, hb, Option.bind_some] using hs)
    | (cases fl <;> simp_all [styOf?])

theorem styOfK?_compatIn_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType} {s : Sty}
    (hK : KindsAt es E.right) (hR : RelKindsL es E) (hc : TopComplete E.left t')
    (h : C.tyCompatIn R E t' t = true) (hs : sigStyOf? es T t fl = some s) : styOfK? es T E.left t' fl = some s := by
  replace hs := sigStyOf?_some hs
  cases t
  case enum a =>
    obtain ⟨k, hk, hs⟩ := styOf?_enum_some hs
    cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h
    case int k' =>
      rw [hK _ _ hk] at h
      simp only [Option.any_some] at h
      obtain rfl := IntKind.eq_of_beq' h
      exact hs
    case enum b =>
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (hc b rfl)
      obtain rfl := hR b a k k' hk h hk'
      simp only [styOfK?, hk', Option.bind_some]; exact hs
  all_goals
    cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h
  all_goals first
    | (rename_i a b; cases a <;> cases b <;> first | exact hs | exact absurd h (by decide))
    | (rename_i k k'; obtain rfl := IntKind.eq_of_beq' h; exact hs)
    | (rename_i k b
       cases hb : E.left b <;> simp only [hb, Option.any_none, Option.any_some, Bool.false_eq_true] at h
       obtain rfl := IntKind.eq_of_beq' h
       simpa only [styOfK?, hb, Option.bind_some] using hs)
    | (cases fl <;> simp_all [styOf?])

/-- The signature of a prototyped function type read with the compatible
integer types `K` of its unit's enumerated types (`styOfK?`). -/
def sigOfK? (es : Array EnumInfo) (T : Target) (K : Nat → Option IntKind) (f : FunType) (fl : Bool := false) : Option Sig := do
  let ps ← f.params.mapM fun q => styOfK? es T K q.ty fl
  let fns := fnMarks f.params
  match f.ret.ty with
  | .void => pure { params := ps, ret := none, fnParams := fns }
  | t => pure { params := ps, ret := some (← styOfK? es T K t fl), fnParams := fns, fnRet := isFnPtr t }

/-- A function type's parameters and result are complete (`TopComplete`). -/
def SigComplete (K : Nat → Option IntKind) (f : FunType) : Prop :=
  TopComplete K f.ret.ty ∧ ∀ q ∈ f.params, TopComplete K q.ty

private theorem mapM_some_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, _, hx => by cases hx
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, -⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨b, hb⟩
    · exact mapM_some_of_mem hbs y hy

/-- A lowered function type is complete (`SigComplete`), for `K` agreeing
with its table. -/
theorem sigComplete_of_sigOf? {es : Array EnumInfo} {fl : Bool} {T : Target} {K : Nat → Option IntKind} (hK : KindsAt es K)
    {f : FunType} {s : Sig} (h : sigOf? es T f fl = some s) : SigComplete K f := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  simp only [sigOf?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ss, hss, h⟩ := h
  refine ⟨?_, fun q hq => ?_⟩
  · simp only [FunType.ret, QualType.ty]
    rintro b rfl
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, -⟩ := h
    exact topComplete_of_styOf? hK hy b rfl
  · simp only [FunType.params] at hq
    obtain ⟨y, hy⟩ := mapM_some_of_mem hss q hq
    exact topComplete_of_styOf? hK hy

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

theorem mapM_styOfK?_of_styOf? {es : Array EnumInfo} {fl : Bool} (T : Target) {K : Nat → Option IntKind} (hK : KindsAt es K) :
    ∀ {ps : List QualType} {ss : List Sty}, ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss →
      ps.mapM (fun q => styOfK? es T K q.ty fl) = some ss
  | [], _, h => h
  | q :: qs, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOfK?_of_styOf? T hK hs, ss', mapM_styOfK?_of_styOf? T hK hss, rfl⟩

theorem mapM_styOfK?_compatIn_right {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp}
    (hK : KindsAt es E.left) (hR : RelKindsR es E) :
    ∀ {ps ps' : List QualType} {ss : List Sty}, (∀ q ∈ ps', TopComplete E.right q.ty) → C.paramsCompatIn R E ps ps' = true →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss → ps'.mapM (fun q => styOfK? es T E.right q.ty fl) = some ss
  | [], [], _, _, _, h => h
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', ss, hcs, hc, h => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at hc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, QualType.ty] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOfK?_compatIn_right T hK hR (hcs _ (List.mem_cons_self ..)) hc.1 hs, ss',
      mapM_styOfK?_compatIn_right T hK hR (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) hc.2 hss, rfl⟩
  | [], _ :: _, _, _, hc, _ => by simp [C.paramsCompatIn] at hc
  | _ :: _, [], _, _, hc, _ => by cases ‹QualType› <;> simp [C.paramsCompatIn] at hc

theorem mapM_styOfK?_compatIn_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp}
    (hK : KindsAt es E.right) (hR : RelKindsL es E) :
    ∀ {ps ps' : List QualType} {ss : List Sty}, (∀ q ∈ ps', TopComplete E.left q.ty) → C.paramsCompatIn R E ps' ps = true →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss → ps'.mapM (fun q => styOfK? es T E.left q.ty fl) = some ss
  | [], [], _, _, _, h => h
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', ss, hcs, hc, h => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at hc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, QualType.ty] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOfK?_compatIn_left T hK hR (hcs _ (List.mem_cons_self ..)) hc.1 hs, ss',
      mapM_styOfK?_compatIn_left T hK hR (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) hc.2 hss, rfl⟩
  | [], _ :: _, _, _, hc, _ => by cases ‹QualType› <;> simp [C.paramsCompatIn] at hc
  | _ :: _, [], _, _, hc, _ => by simp [C.paramsCompatIn] at hc

theorem sigOfK?_of_sigOf? {es : Array EnumInfo} {fl : Bool} (T : Target) {K : Nat → Option IntKind} (hK : KindsAt es K)
    {f : FunType} {s : Sig} (h : sigOf? es T f fl = some s) : sigOfK? es T K f fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ss, hss, h⟩ := h
  refine ⟨ss, mapM_styOfK?_of_styOf? T hK hss, ?_⟩
  cases r
  case void => exact h
  case enum e =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, styOfK?_of_styOf? T hK hy, rfl⟩
  all_goals exact h

/-- **Compatible prototyped function types have the same signature**: one
of the slice, and one compatible with it, read in its unit's table. -/
theorem sigOfK?_compatIn_right {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (hK : KindsAt es E.left) (hR : RelKindsR es E) (hgc : SigComplete E.right g)
    (h : C.funCompatIn R E f g = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s : Sig}
    (hs : sigOf? es T f fl = some s) : sigOfK? es T E.right g fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  obtain ⟨hgr, hgp⟩ := hgc
  simp only [FunType.ret, FunType.params, QualType.ty] at hgr hgp
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hs ⊢
  obtain ⟨ss, hss, hs⟩ := hs
  refine ⟨ss, mapM_styOfK?_compatIn_right T hK hR hgp hps hss, ?_⟩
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
    have hy' := styOfK?_compatIn_right T hK hR hgr hr hy
    have hfr := isFnPtr_compatIn hr
    cases r' <;> first | exact absurd rfl hv' | simp_all

theorem sigOfK?_compatIn_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (hK : KindsAt es E.right) (hR : RelKindsL es E) (hgc : SigComplete E.left g)
    (h : C.funCompatIn R E g f = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s : Sig}
    (hs : sigOf? es T f fl = some s) : sigOfK? es T E.left g fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  obtain ⟨hgr, hgp⟩ := hgc
  simp only [FunType.ret, FunType.params, QualType.ty] at hgr hgp
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hs ⊢
  obtain ⟨ss, hss, hs⟩ := hs
  refine ⟨ss, mapM_styOfK?_compatIn_left T hK hR hgp hps hss, ?_⟩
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
    have hy' := styOfK?_compatIn_left T hK hR hgr hr hy
    have hfr := (isFnPtr_compatIn hr).symm
    cases r' <;> first | exact absurd rfl hv' | simp_all

/-- `styOfK?` does not read the table it lowers with: an enumerated type
is read through `K`. -/
theorem styOfK?_tbl {es es' : Array EnumInfo} {T : Target} {K : Nat → Option IntKind} {c : CType} {fl : Bool} :
    styOfK? es T K c fl = styOfK? es' T K c fl := by
  cases c with
  | enum e => simp only [styOfK?]; cases K e with | none => rfl | some k => cases fl <;> cases k <;> rfl
  | _ => cases fl <;> first | rfl | (rename_i k; cases k <;> rfl)

theorem sigOfK?_tbl {es es' : Array EnumInfo} {T : Target} {K : Nat → Option IntKind} {f : FunType} {fl : Bool} :
    sigOfK? es T K f fl = sigOfK? es' T K f fl := by
  have h : ∀ c, styOfK? es T K c fl = styOfK? es' T K c fl := fun _ => styOfK?_tbl
  unfold sigOfK?
  simp only [h]

/-- Two compatible prototyped function types of the slice, each lowered
at its unit's table (`es₁`, `es₂`), have the same signature, for `E`
reading those tables' enumerated types (`KindsAt`, `RelKindsR`: so
within one unit, `C.EnumCmp.within`, and across units,
`C.Linked.enumRel`, `kindsAt_enumRel_left`). -/
theorem sigOf?_compatIn {es₁ es₂ : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType}
    (hL : KindsAt es₁ E.left) (hRk : KindsAt es₂ E.right) (hR : RelKindsR es₁ E)
    (h : C.funCompatIn R E f g = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s s' : Sig}
    (hs : sigOf? es₁ T f fl = some s) (hs' : sigOf? es₂ T g fl = some s') : s = s' := by
  have := (sigOfK?_compatIn_right T hL hR (sigComplete_of_sigOf? hRk hs') h hf hg hs).symm.trans
    (sigOfK?_tbl.trans (sigOfK?_of_sigOf? T hRk hs'))
  exact Option.some.inj this

/-- `sigOf?_compatIn` within one unit (`C.EnumCmp.within`). -/
theorem sigOf?_compatWithin {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {f g : FunType}
    (h : C.funCompatIn R (C.EnumCmp.within es) f g = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s s' : Sig}
    (hs : sigOf? es T f fl = some s) (hs' : sigOf? es T g fl = some s') : s = s' :=
  sigOf?_compatIn T (kindsAt_enumKind es) (kindsAt_enumKind es) (relKindsR_within es) h hf hg hs hs'

/-! #### The linked program's enumerated types (`C.Linked.enumRel`) -/

theorem kindsAt_enumRel_left (L : C.Linked) (u₁ u₂ : Nat) : KindsAt (L.enums u₁) (L.enumRel u₁ u₂).left :=
  kindsAt_enumKind _

theorem kindsAt_enumRel_right (L : C.Linked) (u₁ u₂ : Nat) : KindsAt (L.enums u₂) (L.enumRel u₁ u₂).right :=
  kindsAt_enumKind _

private theorem enumKind_some {es : Array EnumInfo} {a : Nat} {k : IntKind} (h : C.enumKind es a = some k) :
    ∃ e, es[a]? = some e ∧ e.complete = true ∧ e.compatible = k := by
  unfold C.enumKind at h
  split at h
  · rename_i e he
    split at h
    · cases h; exact ⟨e, he, by assumption, rfl⟩
    · cases h
  · cases h

/-- Entries of two units `C.Linked.enumRel` relates have one compatible
type when both are complete (`C.enumMatch`). -/
theorem enumRel_kinds {L : C.Linked} {u₁ u₂ a b : Nat} {k k' : IntKind} (hr : (L.enumRel u₁ u₂).rel a b = true)
    (ha : C.enumKind (L.enums u₁) a = some k) (hb : C.enumKind (L.enums u₂) b = some k') : k' = k := by
  simp only [C.Linked.enumRel] at hr
  by_cases hu : u₁ = u₂
  · subst hu
    rw [if_pos rfl] at hr
    obtain rfl := Nat.eq_of_beq_eq_true hr
    rw [ha] at hb; exact (Option.some.inj hb).symm
  · rw [if_neg hu] at hr
    obtain ⟨e, he, hc, rfl⟩ := enumKind_some ha
    obtain ⟨e', he', hc', rfl⟩ := enumKind_some hb
    rw [he, he'] at hr
    simp only [C.enumMatch, hc, hc', Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hr
    exact (IntKind.eq_of_beq' hr.2.1.1.1).symm

theorem relKindsR_enumRel (L : C.Linked) (u₁ u₂ : Nat) : RelKindsR (L.enums u₁) (L.enumRel u₁ u₂) :=
  fun _ _ _ _ ha hr hb => enumRel_kinds hr (Frontend.Slice.enumSliceKind?_enumKind ha) hb

theorem relKindsL_enumRel (L : C.Linked) (u₁ u₂ : Nat) : RelKindsL (L.enums u₂) (L.enumRel u₁ u₂) :=
  fun _ _ _ _ hb hr ha => (enumRel_kinds hr ha (Frontend.Slice.enumSliceKind?_enumKind hb)).symm

/-- `sigOf?_compatIn` across the linked program's units, each type lowered
at its unit's table. -/
theorem sigOf?_compatLinked {fl : Bool} (T : Target) {L : C.Linked} {u₁ u₂ : Nat} {R : Nat → Nat → Bool} {f g : FunType}
    (h : C.funCompatIn R (L.enumRel u₁ u₂) f g = true) (hf : f.prototyped = true) (hg : g.prototyped = true) {s s' : Sig}
    (hs : sigOf? (L.enums u₁) T f fl = some s) (hs' : sigOf? (L.enums u₂) T g fl = some s') : s = s' :=
  sigOf?_compatIn T (kindsAt_enumRel_left L u₁ u₂) (kindsAt_enumRel_right L u₁ u₂) (relKindsR_enumRel L u₁ u₂) h hf hg hs hs'

/-- Compatible types of two units (`C.Linked.enumRel`), each lowered at
its unit's table, lower alike. -/
theorem styOf?_compatLinked {fl : Bool} (T : Target) {L : C.Linked} {u₁ u₂ : Nat} {R : Nat → Nat → Bool} {t t' : CType}
    (h : C.tyCompatIn R (L.enumRel u₁ u₂) t t' = true) {s s' : Sty}
    (hs : styOf? (L.enums u₁) T t fl = some s) (hs' : styOf? (L.enums u₂) T t' fl = some s') : s = s' := by
  have h1 := styOfK?_compatIn_right T (kindsAt_enumRel_left L u₁ u₂) (relKindsR_enumRel L u₁ u₂)
    (topComplete_of_styOf? (kindsAt_enumRel_right L u₁ u₂) (sigStyOf?_of_styOf? hs')) h (sigStyOf?_of_styOf? hs)
  have h2 := styOfK?_of_styOf? T (kindsAt_enumRel_right L u₁ u₂) (sigStyOf?_of_styOf? hs')
  exact Option.some.inj (h1.symm.trans (styOfK?_tbl.trans h2))

/-- A definition's type is complete (`C.byValComplete`) at its unit's
table, so `SigComplete` at its compatible integer types. -/
theorem sigComplete_of_byVal {cs : Array Composite} {es : Array EnumInfo} {t : FunType}
    (h : (t.ret :: t.params).all (fun q => C.byValComplete cs es q.ty) = true) : SigComplete (C.enumKind es) t := by
  have key : ∀ c : CType, C.byValComplete cs es c = true → TopComplete (C.enumKind es) c := by
    rintro c hc b rfl
    simp only [C.byValComplete, Option.any_eq_true] at hc
    obtain ⟨e, he, hc⟩ := hc
    simp [C.enumKind, he, hc]
  simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨key _ h.1, fun q hq => key _ (h.2 q hq)⟩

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

theorem sigComplete_retOnly {K : Nat → Option IntKind} {f : FunType} (h : SigComplete K f) : SigComplete K (retOnly f) :=
  ⟨h.1, fun _ hq => nomatch hq⟩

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
        sigOf? (L.enums x.1) T x.2.type fl = some d.sig ∧ d.variadic = declVariadic x.2.type)
    (hes : L.enums u = es) :
    Lc.ExtSigOK decls sym sig := by
  intro ds hds d hdm hname
  obtain ⟨x, hx, hxp, hxs, hxv⟩ := hd ds hds d hdm hname
  obtain ⟨⟨-, htp, hbv, -, hdecl⟩, -, ⟨hcall, hta⟩⟩ := h
  have htc := sigComplete_of_byVal hbv
  subst hes
  obtain ⟨R₁, -, -, h1⟩ := hdecl x hx
  obtain ⟨R₂, -, -, h2⟩ := hcall
  simp only [C.tyCompatIn] at h1 h2
  -- `s`: `t`'s signature (read in its home's table), which starts the
  -- call's, and is the call's when `t` is not variadic.
  obtain ⟨s, e2, hpre, hret, hfpre, hfret, hfull⟩ :
      ∃ s, sigOfK? (L.enums u) T (L.enumRel h' u).left t fl = some s ∧ s.params <+: sig.params ∧ s.ret = sig.ret ∧
        s.fnParams = sig.fnParams.take s.params.length ∧ s.fnRet = sig.fnRet ∧ (t.variadic = false → s = sig) := by
    rcases hp with hp | ⟨hfp, hfn, hat, ha⟩
    · obtain ⟨s, hs, hpre, hret, hfpre, hfret⟩ := sigOf?_callType hsig
      have e2 := sigOfK?_compatIn_left T (kindsAt_enumRel_right L h' u) (relKindsL_enumRel L h' u) htc h2 hp htp hs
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
      have e2 := sigOfK?_compatIn_left T (kindsAt_enumRel_right L h' u) (relKindsL_enumRel L h' u)
        htc h2' rfl htp hsig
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
    have e1 := sigOfK?_compatIn_right T (kindsAt_enumRel_left L x.1 h') (relKindsR_enumRel L x.1 h') htc h1 hxp' htp hxs
    have hds : d.sig = s := Option.some.inj (e1.symm.trans (sigOfK?_tbl.trans e2))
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
    have e1 := sigOfK?_compatIn_right T (kindsAt_enumRel_left L x.1 h') (relKindsR_enumRel L x.1 h')
      (sigComplete_retOnly htc) (funCompatIn_retOnly h1) rfl rfl hxs'
    have e2' := (sigOfK?_tbl (es' := L.enums x.1)).symm.trans (sigOfK?_retOnly T _ e2)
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

theorem PtrObj.styOfK {es : Array EnumInfo} {T : Target} {K : Nat → Option IntKind} {fl : Bool} {c : CType} (h : PtrObj c) :
    styOfK? es T K c fl = some .ptr := by
  obtain ⟨⟨x, rfl⟩, -⟩ := h; cases fl <;> rfl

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
    (hK : KindsAt es E.right) (hR : RelKindsL es E) (hc : TopComplete E.left t.ret.ty)
    (hr : C.tyCompatIn R E t.ret.ty g.ret.ty = true) (hlen : t.params.length = g.params.length)
    (ht : ∀ q ∈ t.params, PtrObj q.ty) (hg : ∀ q ∈ g.params, PtrObj q.ty) {s : Sig}
    (hs : sigOf? es T g fl = some s) : sigOfK? es T E.left t fl = some s := by
  have h1 : t.params.mapM (fun q => styOfK? es T E.left q.ty fl) = some (List.replicate t.params.length .ptr) :=
    mapM_const fun q hq => (ht q hq).styOfK
  have h2 : g.params.mapM (fun q => sigStyOf? es T q.ty fl) = some (List.replicate g.params.length .ptr) :=
    mapM_const fun q hq => (hg q hq).styOf
  have hm := (fnMarks_ptrObj ht).trans ((congrArg (List.replicate · false) hlen).trans (fnMarks_ptrObj hg).symm)
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := t
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.params, FunType.ret, QualType.ty] at h1 h2 hm hlen hr hc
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
    have hy' := styOfK?_compatIn_left T hK hR hc hr hy
    have hfr := isFnPtr_compatIn hr
    clear hK hR hc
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
        sigOf? (L.enums x.1) T x.2.type fl = some d.sig ∧ d.variadic = declVariadic x.2.type)
    (hes : L.enums u = es) :
    Lc.ExtSigOK decls sym sig := by
  intro ds hds d hdm hname
  obtain ⟨x, hx, hxp, hxs, hxv⟩ := hd ds hds d hdm hname
  obtain ⟨⟨-, htp, hbv, -, hdecl⟩, -, ⟨hcall, hargs⟩⟩ := h
  have htc := sigComplete_of_byVal hbv
  subst hes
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
    have e1 := sigOfK?_compatIn_right T (kindsAt_enumRel_left L x.1 h') (relKindsR_enumRel L x.1 h')
      (sigComplete_retOnly htc) (funCompatIn_retOnly h1) rfl rfl hxs'
    have hro := sigOf?_retOnly T hsig
    have hcr : retOnly (Frontend.Slice.callType fty args) = retOnly fty := by
      simp only [retOnly, Frontend.Slice.callType]; split <;> rfl
    rw [hcr] at hro
    have e2 := sigOfK?_compatIn_left T (kindsAt_enumRel_right L h' u) (relKindsL_enumRel L h' u)
      (sigComplete_retOnly htc) (funCompatIn_retOnly h2) rfl rfl hro
    have hds := Option.some.inj (e1.symm.trans (sigOfK?_tbl.trans e2))
    have hvar : d.variadic = true := by
      rw [hxv, declVariadic]; simp only [Bool.not_eq_true] at hxp'; simp [hxp']
    unfold Lc.DeclSigOK
    simp only [hvar, ↓reduceIte, hds]
    exact ⟨List.nil_prefix, trivial, by simp, trivial⟩
  have hxp' : x.2.type.prototyped = true := by simpa using hxq
  have e1 := sigOfK?_compatIn_right T (kindsAt_enumRel_left L x.1 h') (relKindsR_enumRel L x.1 h') htc h1 hxp' htp hxs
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
    have hsm : (styOfK? (L.enums x.1) T (L.enumRel x.1 h').right q.ty fl).isSome = true := by
      cases hm : t.params.mapM (fun q => styOfK? (L.enums x.1) T (L.enumRel x.1 h').right q.ty fl) with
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
  have e2 := sigOfK?_ptrs T (kindsAt_enumRel_right L h' u) (relKindsL_enumRel L h' u) htc.1 hr hlen hts
    (by rw [hct]; intro q hq; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq; exact hpa a ha) hsig
  have hds : d.sig = { sig with vaTys := [], va := false } := Option.some.inj (e1.symm.trans (sigOfK?_tbl.trans e2))
  have hvar : d.variadic = false := by
    rw [hxv, declVariadic, hxp', funCompatIn_variadic h1 hxp' htp, htv]; rfl
  unfold Lc.DeclSigOK
  rw [hvar]
  have hv := hvt hfv
  have hb := hvb hfv
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hds]; cases sig; simp only at hv hb; subst hv hb; rfl

/-- A parameter or result type the lowering reads at the unit's slice
kinds (`styOfK?` at `C.enumKind`) lowers as `styOf?` when its
enumerated type, if any, is of the slice (`Slice.enumSliceKind?`). -/
theorem styOf?_of_styOfK? {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (hc : TopComplete (Frontend.Slice.enumSliceKind? es) t) (h : styOfK? es T (C.enumKind es) t fl = some s) :
    sigStyOf? es T t fl = some s := by
  cases t
  case enum e =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hc e rfl)
    simp only [styOfK?, Frontend.Slice.enumSliceKind?_enumKind hk, Option.bind_some] at h
    exact (styOf?_enum hk).trans h
  all_goals exact h

theorem mapM_styOf?_of_styOfK? {es : Array EnumInfo} {fl : Bool} (T : Target) :
    ∀ {ps : List QualType} {ss : List Sty}, (∀ q ∈ ps, TopComplete (Frontend.Slice.enumSliceKind? es) q.ty) →
      ps.mapM (fun q => styOfK? es T (C.enumKind es) q.ty fl) = some ss →
      ps.mapM (fun q => sigStyOf? es T q.ty fl) = some ss
  | [], _, _, h => h
  | q :: qs, ss, hc, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    exact ⟨s, styOf?_of_styOfK? (hc q (List.mem_cons_self ..)) hs, ss',
      mapM_styOf?_of_styOfK? T (fun q' hq => hc q' (List.mem_cons_of_mem _ hq)) hss, rfl⟩

/-- `sigOfK?` at the unit's compatible integer types is `sigOf?` for a
function type whose enumerated parameters and result are of the slice. -/
theorem sigOf?_of_sigOfK? {es : Array EnumInfo} {fl : Bool} (T : Target) {f : FunType} {s : Sig}
    (hc : SigComplete (Frontend.Slice.enumSliceKind? es) f) (h : sigOfK? es T (C.enumKind es) f fl = some s) :
    sigOf? es T f fl = some s := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨hr, hps⟩ := hc
  simp only [sigOf?, sigOfK?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h hr hps ⊢
  obtain ⟨ss, hss, h⟩ := h
  refine ⟨ss, mapM_styOf?_of_styOfK? T hps hss, ?_⟩
  cases r
  case void => exact h
  all_goals
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, styOf?_of_styOfK? hr hy, rfl⟩

theorem sigComplete_enumKind {es : Array EnumInfo} {f : FunType}
    (hc : SigComplete (Frontend.Slice.enumSliceKind? es) f) : SigComplete (C.enumKind es) f := by
  have key : ∀ t, TopComplete (Frontend.Slice.enumSliceKind? es) t → TopComplete (C.enumKind es) t :=
    fun t h b hb => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h b hb)
      simp [Frontend.Slice.enumSliceKind?_enumKind hk]
  exact ⟨key _ hc.1, fun q hq => key _ (hc.2 q hq)⟩

/-- **Within one unit, a function type compatible with one of the slice
lowers to its signature**, when its own enumerated parameters and result
are of the slice (`SigComplete` at `Slice.enumSliceKind?`): `C.funCompatIn`
with the unit's own enumerated types (`C.EnumCmp.within`) lets an
enumerated type stand for its compatible integer type (C17 6.7.2.2p4). -/
theorem sigOf?_compatWithin_left {es : Array EnumInfo} {fl : Bool} (T : Target) {R : Nat → Nat → Bool} {f g : FunType}
    (h : C.funCompatIn R (C.EnumCmp.within es) g f = true) (hf : f.prototyped = true) (hg : g.prototyped = true)
    (hc : SigComplete (Frontend.Slice.enumSliceKind? es) g) {s : Sig} (hs : sigOf? es T f fl = some s) :
    sigOf? es T g fl = some s :=
  sigOf?_of_sigOfK? T hc
    (sigOfK?_compatIn_left T (kindsAt_enumKind es) (relKindsL_within es) (sigComplete_enumKind hc) h hf hg hs)

/-- A parameter or result type of the slice's signatures (`sliceSig`,
`funTypeOk`: of `sigTyOk`, floating or `void`) holds an enumerated type
only of the slice. -/
theorem topSlice_of_sig {es : Array EnumInfo} {q : QualType} {vo : Bool}
    (h : (Frontend.Typed.sigTyOk es q vo || (Frontend.Slice.QualType.flt? q).isSome || Frontend.Slice.isVoidTy q) = true) :
    TopComplete (Frontend.Slice.enumSliceKind? es) q.ty := by
  rintro e he
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at he; subst he
  cases vo <;> simp [Frontend.Typed.sigTyOk, Frontend.Slice.QualType.slice?, Frontend.Slice.QualType.sliceV?,
    Frontend.Slice.CType.slice?, Frontend.Slice.CType.sliceV?, Frontend.Slice.QualType.flt?,
    Frontend.Slice.isVoidTy] at h ⊢ <;> split at h <;> simp_all

/-- A parameter type of the slice (`Slice.QualType.sliceAt?` or floating)
holds an enumerated type only of the slice. -/
theorem topSlice_of_sliceAt {es : Array EnumInfo} {q : QualType} {vo : Bool}
    (h : (Frontend.Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Frontend.Slice.QualType.flt? q).isSome = true) :
    TopComplete (Frontend.Slice.enumSliceKind? es) q.ty :=
  topSlice_of_sig (vo := vo) (by
    rcases h with h | h <;> cases vo <;> simp_all [Frontend.Typed.sigTyOk])

end VerifiedCC.Proof.Common
