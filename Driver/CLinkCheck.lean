/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.Frontend.Slice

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
Its one check beyond it, `enumOK`, is the gate's: the semantics has no
enumerated objects, so the gate refuses enumerated types in the
structures and unions a linked symbol's declarations reach.
-/

namespace Driver.CLinkCheck

open VerifiedCC.C CFrontend CFrontend.Ast

/-- `C.DeclTypeOK`, decided. -/
def declTypeOKB (T : Target) (cs : Array Composite) (t : CType) : Bool :=
  (objSize T cs t).isSome ||
    match t with
    | .array e .incomplete => (scalarSize T e.ty).isSome
    | _ => false

theorem declTypeOKB_sound {T : Target} {cs : Array Composite} {t : CType}
    (h : declTypeOKB T cs t = true) : DeclTypeOK T cs t := by
  unfold declTypeOKB at h
  unfold DeclTypeOK
  cases hs : (objSize T cs t).isSome
  · simp only [hs, Bool.false_or] at h
    right
    match t, h with
    | .array e .incomplete, h => exact ⟨e, rfl, h⟩
  · exact .inl rfl

/-- `C.Linked.DeclUsed`, decided. -/
def declUsedB (L : Linked) (d : Nat × GlobalVar) : Bool :=
  d.2.status != .declaration ||
    match L.units[d.1]? with
    | some P => (usedSyms P).contains d.2.symbol
    | none => false

theorem declUsedB_complete {L : Linked} {d : Nat × GlobalVar} (h : L.DeclUsed d) :
    declUsedB L d = true := by
  unfold declUsedB
  rcases h with h | ⟨P, hP, hm⟩
  · have : (d.2.status != .declaration) = true := by revert h; cases d.2.status <;> decide
    simp [this]
  · simp [hP, hm]

/-! ### Compatibility across units, decided

`C.Linked.CompatBy` asks for a relation between two units' composite
tables that relates only member-by-member compatible entries. The
checker builds the candidate: the pairs of entries a parallel walk of
the two types meets where both name a structure or union (`tyPairs`),
closed under the pairs of their members' types (`closure`); then checks
that every pair in it matches (`compMatch`, with the candidate for the
members' pairs), and within one unit that it relates each entry only to
itself. That check alone makes the candidate a witness
(`compatB_sound`); how it was built matters only for completeness. -/

mutual
/-- The pairs of entries (unit `u₁`'s, unit `u₂`'s) at which a parallel
walk of two types meets a structure or union in both: those
`tyCompatIn` asks its relation of. -/
def tyPairs : CType → CType → List (Nat × Nat)
  | .pointer a, .pointer b => qtPairs a b
  | .array a _, .array b _ => qtPairs a b
  | .function f, .function g => funPairs f g
  | .composite a, .composite b => [(a, b)]
  | _, _ => []
  termination_by structural t => t

def qtPairs : QualType → QualType → List (Nat × Nat)
  | .mk t _ _, .mk t' _ _ => tyPairs t t'
  termination_by structural q => q

def funPairs : FunType → FunType → List (Nat × Nat)
  | .mk r ps _ _, .mk r' ps' _ _ => qtPairs r r' ++ paramsPairs ps ps'
  termination_by structural f => f

def paramsPairs : List QualType → List QualType → List (Nat × Nat)
  | q :: qs, q' :: qs' => qtPairs q q' ++ paramsPairs qs qs'
  | _, _ => []
  termination_by structural qs => qs
end

/-- The pairs of entries the members of entries `a` and `b` lead to. -/
def memberPairs (cs₁ cs₂ : Array Composite) (p : Nat × Nat) : List (Nat × Nat) :=
  match cs₁[p.1]?, cs₂[p.2]? with
  | some c, some c' => (c.members.toList.zip c'.members.toList).flatMap fun mm => qtPairs mm.1.type mm.2.type
  | _, _ => []

/-- The pairs reachable from `frontier` through `memberPairs`, with
`seen`, in at most `rounds` rounds (each adds a pair not seen, so
`cs₁.size * cs₂.size + 1` rounds reach the closure of pairs of entries;
a pair of no entries leads nowhere). -/
def closure (cs₁ cs₂ : Array Composite) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, seen, frontier => seen ++ frontier
  | _ + 1, seen, [] => seen
  | rounds + 1, seen, frontier@(_ :: _) =>
    let seen' := seen ++ frontier
    closure cs₁ cs₂ rounds seen' (((frontier.flatMap (memberPairs cs₁ cs₂)).filter fun p => !seen'.contains p).eraseDups)

/-- The relation of a list of pairs. -/
def relOf (cl : List (Nat × Nat)) (a b : Nat) : Bool := cl.contains (a, b)

/-- A pair of the candidate relation `R` matches (`C.compMatch`, with
the units' relation `E` of enumerated types). -/
def pairOK (cs₁ cs₂ : Array Composite) (R E : Nat → Nat → Bool) (p : Nat × Nat) : Bool :=
  match cs₁[p.1]?, cs₂[p.2]? with
  | some c, some c' => compMatch R E c c'
  | _, _ => false

/-- The candidate relation for the check `P`, from the pairs `init` its
types meet. -/
def candidate (L : Linked) (u₁ u₂ : Nat) (init : List (Nat × Nat)) : List (Nat × Nat) :=
  closure (L.comps u₁) (L.comps u₂) ((L.comps u₁).size * (L.comps u₂).size + 1) [] init.eraseDups

/-- `C.Linked.CompatBy`, checked of the candidate. -/
def compatB (L : Linked) (u₁ u₂ : Nat) (init : List (Nat × Nat)) (P : (Nat → Nat → Bool) → Bool) : Bool :=
  (candidate L u₁ u₂ init).all (pairOK (L.comps u₁) (L.comps u₂) (relOf (candidate L u₁ u₂ init)) (L.enumRel u₁ u₂)) &&
    (u₁ != u₂ || (candidate L u₁ u₂ init).all fun p => p.1 == p.2) &&
    P (relOf (candidate L u₁ u₂ init))

theorem compatB_sound {L : Linked} {u₁ u₂ : Nat} {init : List (Nat × Nat)} {P : (Nat → Nat → Bool) → Bool}
    (h : compatB L u₁ u₂ init P = true) : L.CompatBy u₁ u₂ P := by
  unfold compatB at h
  generalize candidate L u₁ u₂ init = cl at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨relOf cl, fun a b hab => ?_, fun he a b hab => ?_, h3⟩
  · have hm : (a, b) ∈ cl := by simpa [relOf] using hab
    have := h1 _ hm
    unfold pairOK at this
    split at this
    · rename_i c c' hc hc'
      exact ⟨c, c', hc, hc', this⟩
    · cases this
  · have hm : (a, b) ∈ cl := by simpa [relOf] using hab
    rcases h2 with h2 | h2
    · exact absurd he h2
    · exact h2 _ hm

/-- `C.Linked.CompatTy`, decided (soundly). -/
def compatTyB (L : Linked) (u₁ u₂ : Nat) (t₁ t₂ : CType) : Bool :=
  compatB L u₁ u₂ (tyPairs t₁ t₂) (tyCompatIn · (L.enumRel u₁ u₂) t₁ t₂)

theorem compatTyB_sound {L : Linked} {u₁ u₂ : Nat} {t₁ t₂ : CType} (h : compatTyB L u₁ u₂ t₁ t₂ = true) :
    L.CompatTy u₁ u₂ t₁ t₂ :=
  compatB_sound h

/-- The number of bytes `initItemBytes` gives for an item, without
building them: a zero run's length is its count, so a large tentative
or zero-initialised array costs nothing (PR 21's fifth review). -/
def itemLen (L : Linked) (u : Nat) : DataItem → Option Nat
  | .zeros n => some n
  | .int w v => some (bytesOfInt w v).length
  | .float32 _ => some 4
  | .float64 _ => some 8
  | .addr sym _ => (L.resolve u sym).map fun _ => 8
  | .float80 _ | .float128 _ => none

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
  match objSize L.target (L.comps d.1) d.2.type.ty with
  | some n => match d.2.init with
    | some i => (i.flat.toList.mapM (itemLen L d.1)).map List.sum == some n
    | none => true
  | none => true

theorem initOKB_sound {L : Linked} {d : Nat × GlobalVar} (h : initOKB L d = true) :
    ∀ n, objSize L.target (L.comps d.1) d.2.type.ty = some n → ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n := by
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

/-- The conditions of `C.Linked.WF` on one symbol, decided, and the
compiler slice's refusal of thread-local objects unless `allowTls`
(`symOK` refuses them; `coreProblem` asks whether that refusal is the
only reason a symbol fails). -/
def symOKWith (allowTls : Bool) (L : Linked) (s : Sym) : Bool :=
  decide ((L.objDefs s).length + (L.funDefs s).length ≤ 1) &&
  ((L.objDecls s).isEmpty || (L.funDecls s).isEmpty) &&
  (L.objDecls s).all (fun d => (L.objDecls s).all fun d' =>
    decide (d.2.type.quals = d'.2.type.quals) && compatTyB L d.1 d'.1 d.2.type.ty d'.2.type.ty) &&
  (L.funDecls s).all (fun d => (L.funDecls s).all fun d' =>
    compatTyB L d.1 d'.1 (.function d.2.type) (.function d'.2.type)) &&
  (L.funDefs s).all (fun d => !(d.2.2.knr || !d.2.1.type.prototyped) ||
    (L.funDecls s).all fun d' => !d'.2.type.prototyped ||
      (!d'.2.type.variadic &&
        compatB L d'.1 d.1 (paramsPairs d'.2.type.params (d.2.2.params.toList.map (·.incoming)))
          (paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming))))) &&
  (s.unit.isNone || (L.objDefs s).length + (L.funDefs s).length == 1) &&
  (L.objDecls s).all (fun d => !declUsedB L d || declTypeOKB L.target (L.comps d.1) d.2.type.ty) &&
  (L.objDefs s).all (fun d => (objSize L.target (L.comps d.1) d.2.type.ty).isSome) &&
  (L.objDecls s).all (fun d => (L.objDecls s).all fun d' =>
    match objSize L.target (L.comps d.1) d.2.type.ty, objSize L.target (L.comps d'.1) d'.2.type.ty with
    | some n, some n' => n == n'
    | _, _ => true) &&
  (allowTls || (L.objDecls s).all (fun d => !d.2.threadLocal)) &&
  (L.objDecls s).all (fun d => decide (d.2.attrs = {})) &&
  (L.funDecls s).all (fun d => decide (d.2.attrs = {})) &&
  (L.funDecls s).all (fun d => decide (d.2.definition ≠ .inlineOnly)) &&
  (L.objDefs s).all (fun d => (L.objDecls s).all fun d' => decide (d'.2.align ∣ d.2.align)) &&
  (L.objDefs s).all (initOKB L)

/-- The conditions of `C.Linked.WF` on one symbol, and the slice's
refusal of thread-local objects, decided. -/
def symOK (L : Linked) (s : Sym) : Bool := symOKWith false L s

/-- No typed static initialiser of `P` names an object that `P` declares
thread-local (`C.Linked.WF.tlsNoRef`, checked as stated: by the unit's
own declarations, so an unused thread-local declaration does not fail
it). -/
def noTlsRef (P : Program) : Bool :=
  let tls := (P.globals.toList.filter (·.threadLocal)).map (·.symbol)
  tls.isEmpty || P.globals.all fun g => match g.init with
    | some i => (VerifiedCC.C.staticInitRefs i.typed).all fun sym => !tls.contains sym
    | none => true

theorem noTlsRef_sound {P : Program} (h : noTlsRef P = true) :
    ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ VerifiedCC.C.staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym →
        g'.threadLocal = false := by
  intro g hg i hi sym hsym g' hg' he
  cases htl : g'.threadLocal
  · rfl
  exfalso
  have hmem : sym ∈ (P.globals.toList.filter (·.threadLocal)).map (·.symbol) :=
    List.mem_map.mpr ⟨g', List.mem_filter.mpr ⟨hg', htl⟩, he⟩
  simp only [noTlsRef, Bool.or_eq_true, List.isEmpty_iff, Array.all_eq_true'] at h
  rcases h with h | h
  · rw [h] at hmem; cases hmem
  · have h1 := h g (by simpa using hg)
    rw [hi] at h1
    simp only [List.all_eq_true] at h1
    have h2 := h1 sym hsym
    simp at h2 hmem
    obtain ⟨a, ⟨ha, hat⟩, has⟩ := hmem
    exact h2 a ha hat has

/-- **`C.Linked.WF`, decided.** `wfCheck` is the link check, which also
refuses enumerated types reached through structures and unions. It is stricter than `C.Linked.WF` on
thread-local objects, which it refuses (`symOK`) where `C.Linked.WF`
only asks the declarations to agree (`tlsAgree`, `tlsNoAddr`, `tlsNoRef`): the
compiler's slice has no thread-local storage yet (`slice.global`), so
the link check refuses what the semantics alone admits. -/
def wfCore (L : Linked) : Bool :=
  L.units.all (fun P => decide (P.target = L.target.name)) && L.syms.all (symOK L) &&
    L.units.all noTlsRef

theorem symOK_sound {L : Linked} {s : Sym} (h : symOK L s = true) :
    (L.objDefs s).length + (L.funDefs s).length ≤ 1 ∧
    (L.objDecls s = [] ∨ L.funDecls s = []) ∧
    (∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s,
      d.2.type.quals = d'.2.type.quals ∧ L.CompatTy d.1 d'.1 d.2.type.ty d'.2.type.ty) ∧
    (∀ d ∈ L.funDecls s, ∀ d' ∈ L.funDecls s, L.CompatTy d.1 d'.1 (.function d.2.type) (.function d'.2.type)) ∧
    (∀ d ∈ L.funDefs s, (d.2.2.knr = true ∨ d.2.1.type.prototyped = false) → ∀ d' ∈ L.funDecls s,
      d'.2.type.prototyped = true →
        d'.2.type.variadic = false ∧
          L.CompatBy d'.1 d.1 (paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming)))) ∧
    (s.unit.isSome → (L.objDefs s).length + (L.funDefs s).length = 1) ∧
    (∀ d ∈ L.objDecls s, L.DeclUsed d → DeclTypeOK L.target (L.comps d.1) d.2.type.ty) ∧
    (∀ d ∈ L.objDefs s, (objSize L.target (L.comps d.1) d.2.type.ty).isSome) ∧
    (∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s, ∀ n n',
      objSize L.target (L.comps d.1) d.2.type.ty = some n →
      objSize L.target (L.comps d'.1) d'.2.type.ty = some n' → n = n') ∧
    (∀ d ∈ L.objDecls s, d.2.threadLocal = false) ∧
    (∀ d ∈ L.objDecls s, d.2.attrs = {}) ∧
    (∀ d ∈ L.funDecls s, d.2.attrs = {}) ∧
    (∀ d ∈ L.funDecls s, d.2.definition ≠ .inlineOnly) ∧
    (∀ d ∈ L.objDefs s, ∀ d' ∈ L.objDecls s, d'.2.align ∣ d.2.align) ∧
    (∀ d ∈ L.objDefs s, ∀ n, objSize L.target (L.comps d.1) d.2.type.ty = some n →
      ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n) := by
  simp only [symOK, symOKWith, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hz⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  refine ⟨h1, ?_, fun d hd d' hd' => ?_, fun d hd d' hd' => compatTyB_sound (h4 d hd d' hd'), ?_, ?_,
    fun d hd hu => declTypeOKB_sound (by simpa [declUsedB_complete hu] using h7 d hd), h8, ?_, fun d hd => by simpa using h9 d hd, h10, h11, h12, h13,
    fun d hd => initOKB_sound (h14 d hd)⟩
  · simpa [Bool.or_eq_true, List.isEmpty_iff] using h2
  · exact ⟨(h3 d hd d' hd').1, compatTyB_sound (h3 d hd d' hd').2⟩
  · intro d hd hk d' hd' hp
    have h := h5 d hd
    have hk' : (d.2.2.knr || !d.2.1.type.prototyped) = true := by
      rcases hk with hk | hk <;> simp [hk]
    simp only [hk', Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have := h d' hd'
    simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1, compatB_sound this.2⟩
  · intro hu
    rcases (by simpa [Bool.or_eq_true] using h6 : s.unit = none ∨ _) with hn | hn
    · simp [hn] at hu
    · exact hn
  · intro d hd d' hd' n n' hn hn'
    have := hz d hd d' hd'
    rw [hn, hn'] at this
    simpa using this

/-- **Soundness**: a set of units `wfCore` accepts links (`C.Linked.WF`). -/
theorem wfCore_sound {L : Linked} (h : wfCore L = true) : L.WF := by
  simp only [wfCore, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hs⟩, hn⟩ := h
  have k := fun s m => symOK_sound (hs s m)
  exact ⟨ht, fun s m => (k s m).1, fun s m => (k s m).2.1, fun s m => (k s m).2.2.1,
    fun s m => (k s m).2.2.2.1, fun s m => (k s m).2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.1,
    -- `wfCore` refuses every thread-local object (`symOK`), which gives
    -- `tlsAgree`, `tlsNoAddr` and `tlsNoRef`.
    fun s m d hd d' hd' => by
      rw [(k s m).2.2.2.2.2.2.2.2.2.1 d hd, (k s m).2.2.2.2.2.2.2.2.2.1 d' hd'],
    fun _ _ _ _ _ _ _ _ _ _ s' _ hs' d' hd' => (k s' (List.mem_of_getElem? hs')).2.2.2.2.2.2.2.2.2.1 d' hd',
    fun _ P hP => noTlsRef_sound (hn P (List.mem_of_getElem? hP)),
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- No declaration of the symbol `s`, used or not, names a structure or
union that has, or reaches through its members, a member of an
enumerated, complex or atomic type (`Slice.linkFree`). The semantics compares enumerated
types across units by their tags and constants (`C.enumMatch`, C17
6.2.7p1), but has no enumerated objects (docs/C-SEMANTICS.md,
*Restrictions*), so such members are kept out of linked structures and
unions. The intake refuses this of the
symbols a unit defines or uses (`Slice.checkLinkReach`); this refuses
it of the unused declarations of a symbol another unit contributes,
which `C.Linked.WF` compares too. -/
def enumOK (L : Linked) (s : Sym) : Bool :=
  (L.objDecls s).all (fun d => VerifiedCC.Frontend.Slice.reachAll (L.comps d.1) VerifiedCC.Frontend.Slice.linkFree
      (VerifiedCC.Frontend.Slice.QualType.comps d.2.type)) &&
    (L.funDecls s).all fun d => VerifiedCC.Frontend.Slice.reachAll (L.comps d.1) VerifiedCC.Frontend.Slice.linkFree
      (VerifiedCC.Frontend.Slice.FunType.comps d.2.type)

/-- The walks of `enumUnitsOK`: one per unit (issue #91), of its table,
from the combined roots of every declaration in the unit of a symbol of
the linked program (`Linked.syms`), which are the declarations `enumOK`
checks (`Linked.objDecls`, `Linked.funDecls`: a unit's declaration of `s`
is one whose `symOf` is `s`). -/
def enumWalks (L : Linked) : List (Array Composite × List Nat) :=
  let syms := L.syms
  L.units.zipIdx.map fun (P, u) =>
    (P.composites,
      (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage ∈ syms)).flatMap
          (fun g => VerifiedCC.Frontend.Slice.QualType.comps g.type) ++
        (P.functions.toList.filter fun f => decide (symOf u f.symbol f.linkage ∈ syms)).flatMap
          (fun f => VerifiedCC.Frontend.Slice.FunType.comps f.type))

/-- One walk of `enumUnitsOK`: every structure or union reachable from
`roots` in the table `cs` has no enumerated, complex or atomic member
(`Slice.linkFree`). -/
def enumWalk (cs : Array Composite) (roots : List Nat) : Bool :=
  VerifiedCC.Frontend.Slice.reachAll cs VerifiedCC.Frontend.Slice.linkFree roots

/-- `enumUnitsOK` with its walk `walk` in a monad, so that a test can
count the walks the link check makes (issue #111): `enumUnitsOK` is it
with `enumWalk` in `Id` (DriverTests `enum_units_once`). -/
def enumUnitsOKBy {m : Type → Type} [Monad m] (walk : Array Composite → List Nat → m Bool)
    (L : Linked) : m Bool :=
  (enumWalks L).allM fun (cs, roots) => walk cs roots

/-- `enumOK` of every symbol of the linked program, with one walk of each
unit's table (`enumWalks`), not one per declaration: each `reachAll`
folds over its whole table, so walking per declaration cost symbols
times table entries (1,000 globals over 4,000 structures: 2.5 s against
0.2 s, measured). `enumOK`, one walk per declaration, names the symbol
at fault once this fails. -/
def enumUnitsOK (L : Linked) : Bool :=
  Id.run (enumUnitsOKBy (fun cs roots => pure (enumWalk cs roots)) L)

/-- `wfCheck` given `wfCore`'s result: the one place that combines it
with the enumerated-type guard, so that `problem`, which has computed
`wfCore` already, runs neither test twice (issue #111). -/
def wfCheckWith (core : Bool) (L : Linked) : Bool :=
  core && enumUnitsOK L

/-- **The link check** of units elaborated by the frontend, for any
caller (the driver's post-link gate through `problem`, `--check-image`
of C units, and the tests): `C.Linked.WF` (`wfCore`), and a restriction
of the slice beyond it (not of C17 6.2.7p1, which only asks the types to
be compatible, as `C.Linked.WF` checks): no declaration of a linked
symbol reaches an enumerated member (`enumUnitsOK`, `enumOK`), as the
semantics has no enumerated objects.

Enumerated types elsewhere in a declaration's type are compared by their
tags and constants (`C.enumMatch`; issue #111: a prototype returning
`enum e { A }` fails against a definition returning `enum d { B, C }`
at the same index). The intake refuses them too: an enumerated type
is not a type of the slice (`Slice.QualType.slice?`), so every unit the
driver compiles has none in the type of a symbol it defines or uses,
and a symbol of the link is one some unit defines or uses.

Not checked (issue #91): that the alignment specifiers of an object's
declarations agree, as C17 6.7.5p7 asks of `_Alignas`. The elaborated
unit keeps one effective alignment per object, merged over its
declarations, and records neither which declaration had a specifier,
nor whether it was `_Alignas` or GNU's `aligned` (a minimum, which GCC
links with a larger one on the definition: `aligned(4)` declared against
`aligned(16)` defined), nor a specifier equal to the type's own
alignment. Every link `C.Linked.WF` accepts (each declaration's
alignment divides the definition's, which is what the program needs)
could therefore be valid GNU C, so none is refused for its specifiers. -/
def wfCheck (L : Linked) : Bool :=
  wfCheckWith (wfCore L) L

/-- **Soundness**: a set of units `wfCheck` accepts links (`C.Linked.WF`). -/
theorem wfCheck_sound {L : Linked} (h : wfCheck L = true) : L.WF := by
  simp only [wfCheck, wfCheckWith, Bool.and_eq_true] at h
  exact wfCore_sound h.1

/-- Why units that pass `wfCore` fail `enumUnitsOK`: the first symbol a
declaration of which reaches an enumerated member (`enumOK`). -/
def enumProblem (L : Linked) : String :=
  match L.syms.find? (!enumOK L ·) with
  | some s => s!"a declaration of '{s.name}' names a structure or union that has, or reaches through its members, a member of an enumerated type; enumerated types in structures and unions are outside the slice"
  | none => "the link check fails"

/-- The first static initialiser of `P` whose typed form names a
thread-local object of `P` (`noTlsRef` fails), as the initialised
object's name and the thread-local name. -/
def tlsRefOf (P : Program) : Option (String × String) :=
  let tls := (P.globals.toList.filter (·.threadLocal)).map (·.symbol)
  P.globals.toList.findSome? fun g => g.init.bind fun i =>
    ((VerifiedCC.C.staticInitRefs i.typed).find? tls.contains).map (g.name, ·)

/-- The first static initialiser of `P` whose flattened form takes the
address of a thread-local object of `P` (`C.Linked.WF.tlsNoAddr` fails),
as the initialised object's name and the thread-local name. -/
def tlsAddrOf (P : Program) : Option (String × String) :=
  let tls := (P.globals.toList.filter (·.threadLocal)).map (·.symbol)
  P.globals.toList.findSome? fun g => g.init.bind fun i =>
    i.flat.toList.findSome? fun
      | .addr sym _ => if tls.contains sym then some (g.name, sym) else none
      | _ => none

/-- The message for a static initialiser that names or takes the address
of a thread-local object, a link error whatever the compiler supports
(`tlsRefOf`, `tlsAddrOf`). -/
def tlsInitProblem (L : Linked) : Option String :=
  match L.units.findSome? tlsRefOf, L.units.findSome? tlsAddrOf with
  | some (g, t), _ => some s!"the initialiser of '{g}' names the thread-local object '{t}', which no constant expression may designate (C11 6.6p7, p9: C.Linked.WF.tlsNoRef)"
  | none, some (g, t) => some s!"the initialiser of '{g}' takes the address of the thread-local object '{t}', which is no address constant (C11 6.6p9: C.Linked.WF.tlsNoAddr)"
  | none, none => none

/-- Why units fail `wfCore`: a target, the first symbol whose
declarations do not agree (`symOK`), or the first static initialiser
naming a thread-local object (`noTlsRef`, `tlsRefOf`). A thread-local
object that only the compiler's slice refuses is reported after any
initialiser that names it, which no compiler support would admit
(`tlsInitProblem`). -/
def coreProblem (L : Linked) : Option String :=
  if !L.units.all (fun P => decide (P.target = L.target.name)) then
    some s!"a unit was not elaborated for {L.target.name}"
  else match L.syms.find? (!symOK L ·) with
    | some s => some <|
      -- Thread-local storage: when the declarations agree that it is
      -- thread-local (`tlsAgree`) and the slice's refusal is the only
      -- check the symbol fails, say so; when they agree in all else but
      -- not on thread storage duration, cite that rule.
      if symOKWith true L s then
        if (L.objDecls s).all (·.2.threadLocal) then
          (tlsInitProblem L).getD
            s!"'{s.name}' is a thread-local object (_Thread_local, __thread), which the compiler does not support yet"
        else s!"the declarations of '{s.name}' do not agree on _Thread_local (C11 6.7.1p3: C.Linked.WF.tlsAgree)"
      else s!"the declarations of '{s.name}' do not agree (C11 6.9p5, 6.2.7p2: C.Linked.WF)"
    | none => some <| (tlsInitProblem L).getD "C.Linked.WF fails"

/-- Why the units `progs` (as `srcOf` links them, for x86-64 Linux) do
not pass the link check (`wfCheck`), if they do not: they do not link
(`wfCore`), or link only as the semantics compares enumerated types
(`enumOK`); the message names the first symbol at fault. It is `none`
exactly when `wfCheck` holds (`problem_eq_none`). -/
def problem (progs : List Program) : Option String :=
  let L : Linked := { target := Target.x86_64_linux, units := progs }
  -- `wfCore` once (issue #111): its result decides which diagnosis runs,
  -- so that `symOK` is not run again when only the enumerated-type guard
  -- fails.
  let core := wfCore L
  if wfCheckWith core L then none
  else if core then some (enumProblem L)
  else coreProblem L

theorem coreProblem_ne_none (L : Linked) : coreProblem L ≠ none := by
  unfold coreProblem
  split
  · simp
  · split <;> simp

theorem problem_eq_none (progs : List Program) :
    problem progs = none ↔ wfCheck { target := Target.x86_64_linux, units := progs } = true := by
  -- Through `wfCheckWith` unopened, so that `problem` follows any
  -- change to it.
  unfold problem
  simp only [wfCheck]
  generalize wfCore { target := Target.x86_64_linux, units := progs } = c
  cases h : wfCheckWith c { target := Target.x86_64_linux, units := progs } <;>
    cases c <;> simp [coreProblem_ne_none] <;> split <;> simp

/-- Why the `main` the freestanding startup calls is not a checked `int
main(void)` (or `int main()`), the form `Open.mainEntry` calls (of the
two `C.MainDef` boots): the freestanding startup (`Driver.startupAsm`)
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
