/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Program

/-!
# The source units link: a decision procedure for `C.Linked.WF`

The refinement theorem (`Main.RefinesStatement`) has the premise that the
source units link, `C.Linked.WF` (C11 6.9p5, 6.2.7p2: one definition of
each symbol, compatible declarations across units, …). The driver's
post-link gate checks it of the units it compiled (`problem`), so that a
passing image check does not leave that premise silently false: two
units declaring `int a[4]` and defining `int a[1]` link with `ld` (the
names resolve) but not as C (PR 21's fourth review).

`wfCheck` decides it, field by field, and `wfCheck_sound` proves that it
is sound (`wfCheck L = true → L.WF`). This file is the driver's, not part
of the trusted base: what the theorem assumes is `C.Linked.WF` itself.
-/

namespace Driver.CLinkCheck

open VerifiedCC.C CFrontend CFrontend.Ast

/-- `C.DeclTypeOK`, decided. -/
def declTypeOKB (T : Target) (t : CType) : Bool :=
  (sizeOf T t).isSome ||
    match t with
    | .array e .incomplete => (scalarSize T e.ty).isSome
    | _ => false

theorem declTypeOKB_sound {T : Target} {t : CType} (h : declTypeOKB T t = true) : DeclTypeOK T t := by
  unfold declTypeOKB at h
  unfold DeclTypeOK
  cases hs : (sizeOf T t).isSome
  · simp only [hs, Bool.false_or] at h
    right
    match t, h with
    | .array e .incomplete, h => exact ⟨e, rfl, h⟩
  · exact .inl rfl

/-- `initOK`'s condition for one definition, decided. -/
def initOKB (L : Linked) (d : Nat × GlobalVar) : Bool :=
  match sizeOf L.target d.2.type.ty with
  | some n => match initBytes L d.1 d.2 n with
    | some bs => bs.length == n
    | none => false
  | none => true

theorem initOKB_sound {L : Linked} {d : Nat × GlobalVar} (h : initOKB L d = true) :
    ∀ n, sizeOf L.target d.2.type.ty = some n → ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n := by
  intro n hn
  unfold initOKB at h
  rw [hn] at h
  simp only at h
  cases hb : initBytes L d.1 d.2 n with
  | none => rw [hb] at h; cases h
  | some bs => rw [hb] at h; exact ⟨bs, rfl, by simpa using h⟩

/-- The conditions of `C.Linked.WF` on one symbol, decided. -/
def symOK (L : Linked) (s : Sym) : Bool :=
  decide ((L.objDefs s).length + (L.funDefs s).length ≤ 1) &&
  ((L.objDecls s).isEmpty || (L.funDecls s).isEmpty) &&
  (L.objDecls s).all (fun d => (L.objDecls s).all fun d' =>
    decide (d.2.type.quals = d'.2.type.quals) && tyCompat d.2.type.ty d'.2.type.ty) &&
  (L.funDecls s).all (fun d => (L.funDecls s).all fun d' => tyCompat (.function d.2.type) (.function d'.2.type)) &&
  (L.funDefs s).all (fun d => !(d.2.2.knr || !d.2.1.type.prototyped) ||
    (L.funDecls s).all fun d' => !d'.2.type.prototyped ||
      (!d'.2.type.variadic && paramsCompat d'.2.type.params (d.2.2.params.toList.map (·.incoming)))) &&
  (s.unit.isNone || (L.objDefs s).length + (L.funDefs s).length == 1) &&
  (L.objDecls s).all (fun d => declTypeOKB L.target d.2.type.ty) &&
  (L.objDefs s).all (fun d => (sizeOf L.target d.2.type.ty).isSome) &&
  (L.objDecls s).all (fun d => !d.2.threadLocal) &&
  (L.objDecls s).all (fun d => decide (d.2.attrs = {})) &&
  (L.funDecls s).all (fun d => decide (d.2.attrs = {})) &&
  (L.funDecls s).all (fun d => decide (d.2.definition ≠ .inlineOnly)) &&
  (L.objDefs s).all (fun d => (L.objDecls s).all fun d' => decide (d'.2.align ∣ d.2.align)) &&
  (L.objDefs s).all (initOKB L)

/-- **`C.Linked.WF`, decided.** -/
def wfCheck (L : Linked) : Bool :=
  L.units.all (fun P => decide (P.target = L.target.name)) && L.syms.all (symOK L)

theorem symOK_sound {L : Linked} {s : Sym} (h : symOK L s = true) :
    (L.objDefs s).length + (L.funDefs s).length ≤ 1 ∧
    (L.objDecls s = [] ∨ L.funDecls s = []) ∧
    (∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s,
      d.2.type.quals = d'.2.type.quals ∧ L.CompatTy d.1 d'.1 d.2.type.ty d'.2.type.ty) ∧
    (∀ d ∈ L.funDecls s, ∀ d' ∈ L.funDecls s, L.CompatTy d.1 d'.1 (.function d.2.type) (.function d'.2.type)) ∧
    (∀ d ∈ L.funDefs s, (d.2.2.knr = true ∨ d.2.1.type.prototyped = false) → ∀ d' ∈ L.funDecls s,
      d'.2.type.prototyped = true →
        d'.2.type.variadic = false ∧ paramsCompat d'.2.type.params (d.2.2.params.toList.map (·.incoming)) = true) ∧
    (s.unit.isSome → (L.objDefs s).length + (L.funDefs s).length = 1) ∧
    (∀ d ∈ L.objDecls s, DeclTypeOK L.target d.2.type.ty) ∧
    (∀ d ∈ L.objDefs s, (sizeOf L.target d.2.type.ty).isSome) ∧
    (∀ d ∈ L.objDecls s, d.2.threadLocal = false) ∧
    (∀ d ∈ L.objDecls s, d.2.attrs = {}) ∧
    (∀ d ∈ L.funDecls s, d.2.attrs = {}) ∧
    (∀ d ∈ L.funDecls s, d.2.definition ≠ .inlineOnly) ∧
    (∀ d ∈ L.objDefs s, ∀ d' ∈ L.objDecls s, d'.2.align ∣ d.2.align) ∧
    (∀ d ∈ L.objDefs s, ∀ n, sizeOf L.target d.2.type.ty = some n →
      ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n) := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  refine ⟨h1, ?_, fun d hd d' hd' => ?_, fun d hd d' hd' => h4 d hd d' hd', ?_, ?_,
    fun d hd => declTypeOKB_sound (h7 d hd), h8, fun d hd => by simpa using h9 d hd, h10, h11, h12, h13,
    fun d hd => initOKB_sound (h14 d hd)⟩
  · simpa [Bool.or_eq_true, List.isEmpty_iff] using h2
  · exact h3 d hd d' hd'
  · intro d hd hk d' hd' hp
    have h := h5 d hd
    have hk' : (d.2.2.knr || !d.2.1.type.prototyped) = true := by
      rcases hk with hk | hk <;> simp [hk]
    simp only [hk', Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have := h d' hd'
    simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  · intro hu
    rcases (by simpa [Bool.or_eq_true] using h6 : s.unit = none ∨ _) with hn | hn
    · simp [hn] at hu
    · exact hn

/-- **Soundness**: a set of units `wfCheck` accepts links (`C.Linked.WF`). -/
theorem wfCheck_sound {L : Linked} (h : wfCheck L = true) : L.WF := by
  simp only [wfCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, hs⟩ := h
  have k := fun s m => symOK_sound (hs s m)
  exact ⟨ht, fun s m => (k s m).1, fun s m => (k s m).2.1, fun s m => (k s m).2.2.1,
    fun s m => (k s m).2.2.2.1, fun s m => (k s m).2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Why the units `progs` (as `srcOf` links them, for x86-64 Linux) do
not link, if they do not (`wfCheck`); the message names the first
symbol at fault. -/
def problem (progs : List Program) : Option String :=
  let L : Linked := { target := Target.x86_64_linux, units := progs }
  if wfCheck L then none
  else if !L.units.all (fun P => decide (P.target = L.target.name)) then
    some "a unit was not elaborated for x86_64-linux"
  else match L.syms.find? (!symOK L ·) with
    | some s => some s!"the declarations of '{s.name}' do not agree (C11 6.9p5, 6.2.7p2: C.Linked.WF)"
    | none => some "C.Linked.WF fails"

end Driver.CLinkCheck
