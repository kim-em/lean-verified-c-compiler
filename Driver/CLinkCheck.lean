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

/-- The number of bytes `initItemBytes` gives for an item, without
building them: a zero run's length is its count, so a large tentative
or zero-initialised array costs nothing (PR 21's fifth review). -/
def itemLen (L : Linked) (u : Nat) : DataItem → Option Nat
  | .zeros n => some n
  | .int w v => some (bytesOfInt w v).length
  | .addr sym _ => (L.resolve u sym).map fun _ => 8
  | _ => none

theorem itemLen_eq (L : Linked) (u : Nat) (it : DataItem) :
    itemLen L u it = (initItemBytes L u it).map List.length := by
  cases it <;> simp only [itemLen, initItemBytes, Option.map_some, List.length_replicate, List.length_map]
  case addr sym off => cases L.resolve u sym <;> simp
  all_goals rfl

theorem mapM_itemLen (L : Linked) (u : Nat) :
    ∀ (l : List DataItem), (l.mapM (itemLen L u)).map List.sum =
      ((l.mapM (initItemBytes L u)).map List.flatten).map List.length
  | [] => by simp
  | it :: l => by
    have ih := mapM_itemLen L u l
    rw [List.mapM_cons, List.mapM_cons, itemLen_eq]
    cases initItemBytes L u it with
    | none => simp
    | some bs =>
      cases h : l.mapM (initItemBytes L u) with
      | none =>
        rw [h] at ih
        cases h' : l.mapM (itemLen L u) with
        | none => simp [h']
        | some ns => rw [h'] at ih; simp at ih
      | some bss =>
        rw [h] at ih
        cases h' : l.mapM (itemLen L u) with
        | none => rw [h'] at ih; simp at ih
        | some ns => rw [h'] at ih; simp at ih; simp [ih]

/-- `initOK`'s condition for one definition, decided by the items'
lengths (`itemLen`), in time linear in the number of items, not in the
object's size: a tentative definition's zeros and an initialiser's zero
runs are not expanded (PR 21's fifth review). -/
def initOKB (L : Linked) (d : Nat × GlobalVar) : Bool :=
  match sizeOf L.target d.2.type.ty with
  | some n => match d.2.init with
    | some i => (i.flat.toList.mapM (itemLen L d.1)).map List.sum == some n
    | none => true
  | none => true

theorem initOKB_sound {L : Linked} {d : Nat × GlobalVar} (h : initOKB L d = true) :
    ∀ n, sizeOf L.target d.2.type.ty = some n → ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n := by
  intro n hn
  unfold initOKB at h
  rw [hn] at h
  simp only at h
  unfold initBytes
  cases hi : d.2.init with
  | none => exact ⟨List.replicate n (.int 0), by simp, List.length_replicate⟩
  | some i =>
    rw [hi] at h
    simp only at h
    have e := mapM_itemLen L d.1 i.flat.toList
    have h' : (i.flat.toList.mapM (itemLen L d.1)).map List.sum = some n := by simpa using h
    rw [h'] at e
    cases hb : (i.flat.toList.mapM (initItemBytes L d.1)).map List.flatten with
    | none => rw [hb] at e; cases e
    | some bs =>
      rw [hb] at e
      exact ⟨bs, by simpa using hb, by simpa using e.symm⟩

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

/-- Why the `main` the freestanding startup calls is not a checked `int
main(void)` (or `int main()`), the form `C.MainDef` boots and
`Open.mainEntry` calls: the freestanding startup (`Driver.startupAsm`)
calls the global `main` with no arguments, so a `main(int argc, char
**argv)` would read whatever the argument registers hold (PR 21's fifth
review). The definition must be one of the units compiled here, with
external linkage (PR 21's sixth review): with none, the startup would
call a `main` that a foreign object defines, of whatever signature,
outside the theorems (a GCC object's `int main(int argc, char **argv)`
returned 0, not its argument count). -/
def mainProblem (progs : List Program) : Option String :=
  let mains := progs.flatMap fun P => P.functions.toList.filterMap fun f =>
    if f.symbol == "main" && f.linkage == .external then f.body.map (f, ·) else none
  if mains.isEmpty then
    some "a freestanding link (-nostdlib) must define 'int main(void)' in a C unit compiled by lean-cc in this invocation; a 'main' of a foreign object or an earlier compilation is not checked"
  else match mains.find? fun (d, body) => !(body.params.isEmpty && d.type.ret.ty == .int .int && !d.type.variadic) with
  | some _ => some "a freestanding link (-nostdlib) calls 'main' with no arguments (the driver's startup code), so only 'int main(void)' is supported there"
  | none => none

end Driver.CLinkCheck
