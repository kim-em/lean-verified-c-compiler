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
with `t`, 6.5.2.2p9) has the signature of every prototyped declaration
(`extSigOK_of_extCallOK`), though compatibility is not transitive: the
lowered signature forgets what makes it fail (array lengths, pointees).
-/

namespace VerifiedCC.Proof.Common

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile.Lower

theorem tyCompat_void_left {t : CType} (h : C.tyCompat .void t = true) : t = .void := by
  cases t <;> simp_all [C.tyCompat]

theorem tyCompat_void_right {t : CType} (h : C.tyCompat t .void = true) : t = .void := by
  cases t <;> simp_all [C.tyCompat]

/-- **Compatible types lower alike.** -/
theorem styOf?_compat (T : Target) {t t' : CType} (h : C.tyCompat t t' = true) : styOf? T t = styOf? T t' := by
  cases t <;> cases t' <;> simp_all [C.tyCompat, styOf?]
  rename_i k k'
  obtain rfl := IntKind.eq_of_beq' h; rfl

theorem mapM_styOf?_compat (T : Target) :
    ∀ {ps ps' : List QualType}, C.paramsCompat ps ps' = true →
      ps.mapM (fun q => styOf? T q.ty) = ps'.mapM (fun q => styOf? T q.ty)
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [C.paramsCompat, Bool.and_eq_true] at h
    rw [List.mapM_cons, List.mapM_cons, mapM_styOf?_compat T h.2]
    simp only [QualType.ty, styOf?_compat T h.1]
  | [], _ :: _, h => by simp [C.paramsCompat] at h
  | _ :: _, [], h => by cases ‹QualType› <;> simp [C.paramsCompat] at h

/-- **Compatible prototyped function types have the same signature.** -/
theorem sigOf?_compat (T : Target) {f g : FunType} (h : C.funCompat f g = true) (hf : f.prototyped = true)
    (hg : g.prototyped = true) : sigOf? T f = sigOf? T g := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompat, C.qtCompat, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  have hm := mapM_styOf?_compat T hps
  simp only [sigOf?, FunType.params, FunType.ret, QualType.ty] at hm ⊢
  rw [hm]
  by_cases hv : r = .void
  · subst hv; rw [tyCompat_void_left hr]
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompat_void_right hr)
    have hs := styOf?_compat T hr
    cases r <;> cases r' <;> simp_all [C.tyCompat]

/-! ### Across units, through a relation of composite entries (`C.tyCompatIn`) -/

theorem tyCompatIn_void_left {R E : Nat → Nat → Bool} {t : CType} (h : C.tyCompatIn R E .void t = true) : t = .void := by
  cases t <;> simp_all [C.tyCompatIn]

theorem tyCompatIn_void_right {R E : Nat → Nat → Bool} {t : CType} (h : C.tyCompatIn R E t .void = true) : t = .void := by
  cases t <;> simp_all [C.tyCompatIn]

/-- **Compatible types lower alike.** -/
theorem styOf?_compatIn (T : Target) {R E : Nat → Nat → Bool} {t t' : CType} (h : C.tyCompatIn R E t t' = true) : styOf? T t = styOf? T t' := by
  cases t <;> cases t' <;> simp_all [C.tyCompatIn, styOf?]
  rename_i k k'
  obtain rfl := IntKind.eq_of_beq' h; rfl

theorem mapM_styOf?_compatIn (T : Target) {R E : Nat → Nat → Bool} :
    ∀ {ps ps' : List QualType}, C.paramsCompatIn R E ps ps' = true →
      ps.mapM (fun q => styOf? T q.ty) = ps'.mapM (fun q => styOf? T q.ty)
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at h
    rw [List.mapM_cons, List.mapM_cons, mapM_styOf?_compatIn T (R := R) h.2]
    simp only [QualType.ty, styOf?_compatIn T h.1]
  | [], _ :: _, h => by simp [C.paramsCompatIn] at h
  | _ :: _, [], h => by cases ‹QualType› <;> simp [C.paramsCompatIn] at h

/-- **Compatible prototyped function types have the same signature.** -/
theorem sigOf?_compatIn (T : Target) {R E : Nat → Nat → Bool} {f g : FunType} (h : C.funCompatIn R E f g = true) (hf : f.prototyped = true)
    (hg : g.prototyped = true) : sigOf? T f = sigOf? T g := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [FunType.prototyped] at hf hg
  subst hf hg
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, ite_true, Bool.true_and] at h
  obtain ⟨⟨-, hr⟩, -, hps⟩ := h
  have hm := mapM_styOf?_compatIn T hps
  simp only [sigOf?, FunType.params, FunType.ret, QualType.ty] at hm ⊢
  rw [hm]
  by_cases hv : r = .void
  · subst hv; rw [tyCompatIn_void_left hr]
  · have hv' : r' ≠ .void := fun h' => hv (by subst h'; exact tyCompatIn_void_right hr)
    have hs := styOf?_compatIn T hr
    cases r <;> cases r' <;> simp_all [C.tyCompatIn]

/-- **C's check of an external call gives `Lc`'s** (`Lc.ExtSigOK`): if the
C call of the environment's function `sym` through the prototyped type
`fty` is checked against the definition type `t` (`C.ExtCallOK`), then
its signature `sig` (`sigOf? T fty`) is that of every `Lc` declaration
of `sym` lowered from a prototyped C declaration of `sym` (the lowering's
fact `hd`). The declaration is compatible with `t` (`ExtDefOK`, C17
6.2.7p2), and `t` with `fty` (`ExtTypeOK`, 6.5.2.2p9); all three are
prototyped (`t` by `ExtDefOK`), so all three lower to one signature. -/
theorem extSigOK_of_extCallOK {L : C.Linked} {E : C.EnvSpec} {m : C.Mem} {u : Nat} {sym : String}
    {fty : FunType} {argTys : List CType} {vs : List C.Val} {h' : Nat} {t : FunType} {knr : Bool} (T : Target)
    (h : C.ExtCallOK L E m u sym fty argTys vs h' t knr) (hp : fty.prototyped = true) {sig : Sig}
    (hsig : sigOf? T fty = some sig) (decls : List (List Lc.FuncDecl))
    (hd : ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ L.funDecls ⟨none, sym⟩, x.2.type.prototyped = true ∧ sigOf? T x.2.type = some d.sig) :
    Lc.ExtSigOK decls sym sig := by
  intro ds hds d hdm hname
  obtain ⟨x, hx, hxp, hxs⟩ := hd ds hds d hdm hname
  obtain ⟨⟨-, htp, -, -, hdecl⟩, -, ⟨hcall, -⟩⟩ := h
  obtain ⟨R₁, -, -, h1⟩ := hdecl x hx
  obtain ⟨R₂, -, -, h2⟩ := hcall
  simp only [C.tyCompatIn] at h1 h2
  have := (sigOf?_compatIn T h1 hxp htp).trans ((sigOf?_compatIn T h2 htp hp).trans hsig)
  rw [hxs] at this
  exact Option.some.inj this

end VerifiedCC.Proof.Common
