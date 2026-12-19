/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.Frontend.TypedFacts

/-!
# Symbols of lowered units

The lowering keeps the C semantics' symbols (`Lower.unitRefs`,
`C.unitSyms`), so the linked `Lc` units have the symbols of their C
sources in the same order (`lower_syms`), every reference resolves to the
block the C semantics gives it (`resolve_symRef`), and the functions a
function block designates are the lowerings of the definitions it
designates in the C semantics (`funcIn_of_funDefIn`). Together with equal
startup memories, this is the part of `Lower.correct` that is about
linking.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile

/-! ### Lists of results -/

/-- Two lists related pointwise. -/
inductive Pw {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pw R [] []
  | cons {a b l r} : R a b → Pw R l r → Pw R (a :: l) (b :: r)

/-- `l.mapM f = .ok r` relates the lists pointwise. -/
theorem forall₂_of_mapM {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → Pw (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact .cons ha (forall₂_of_mapM hl)

/-! ### The symbols of one unit -/

theorem symOfRef_refOf (u : Nat) (s : String) (l : Linkage) :
    Lc.symOfRef u (Lower.refOf s l) = C.symOf u s l := by
  unfold Lc.symOfRef Lower.refOf C.symOf
  cases l <;> rfl

theorem unitRefs_syms (u : Nat) (P : Program) : (Lower.unitRefs P).map (Lc.symOfRef u) = C.unitSyms u P := by
  simp [Lower.unitRefs, C.unitSyms, List.map_map, Function.comp_def, symOfRef_refOf]

/-- The symbols of a lowered unit are `Lower.unitRefs` of its source. -/
theorem unit_syms {T : Target} {P : Program} {U : Lc.Unit} {fl : Bool} (h : Lower.unit T P fl = .ok U) :
    U.syms = Lower.unitRefs P := by
  unfold Lower.unit at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- What the intake's decision accepts: the source predicates, `Typed`
and `Scoped`. -/
theorem sourceCheck_ok {p : Program} (h : sourceCheck p = .ok ()) :
    (sourceRejections p).isEmpty = true ∧ Frontend.Typed p ∧ Proof.Progress.Scoped p := by
  unfold sourceCheck at h
  dsimp only at h
  split at h
  · rename_i hr
    split at h
    · rename_i ht
      rw [Bool.and_eq_true] at ht
      exact ⟨hr, ht.1, ht.2⟩
    · cases h
  · cases h


/-! ### The intake and the lowering at the flag -/

/-- The source predicates at the flag `fl` (with the floats slice at
`true`): `sourceRejections` with the first slice's check at the flag
(`Slice.checkAt`). -/
def sourceRejectionsAt (fl : Bool) (p : Program) : Array Frontend.Slice.Rejection :=
  Frontend.Slice.checkAt fl p ++ Frontend.Bounds.check p ++ Frontend.Names.check p

/-- **The intake's decision at the flag** `fl`: `sourceCheck` with the
source predicates and `Typed` at the flag (`sourceRejectionsAt`,
`Typed.checkAt`), and `Scoped`. At `false` it is `sourceCheck`
(`sourceCheckAt_false`); the pin flip makes `sourceCheck` this at
`true`.

As for `sourceCheck`, a caller must check the frontend's `WellTyped`
judgement first (`LeanCFrontend.Check.checkWellTyped`), at either flag:
`TypedAt` does not check all of C's constraints on `switch` (`case` and
`default` only inside a `switch`, C17 6.8.1p2, among others; docs/TRUST.md,
*Callers of the AST API check `WellTyped` first*), so an AST violating
one is accepted here, and by `lowerAt`. -/
def sourceCheckAt (fl : Bool) (p : Program) : Except CompileError Unit :=
  let rs := sourceRejectionsAt fl p
  if rs.isEmpty then
    if Frontend.Typed.checkAt fl p && Proof.Progress.Scoped.check p then .ok ()
    else .error (.internal "lower" "the unit does not have the facts of Typed and Scoped")
  else .error (.rejected rs)

/-- The intake's decision at the flag accepts every unit with the source
predicates, `TypedAt` and `Scoped`. -/
theorem sourceCheckAt_of {fl : Bool} {p : Program} (hr : (sourceRejectionsAt fl p).isEmpty = true)
    (ht : Frontend.TypedAt fl p) (hs : Proof.Progress.Scoped p) : sourceCheckAt fl p = .ok () := by
  unfold sourceCheckAt
  simp only [hr, ite_true, show Frontend.Typed.checkAt fl p = true from ht,
    show Proof.Progress.Scoped.check p = true from hs, Bool.and_self]

theorem sourceCheckAt_false : sourceCheckAt false = sourceCheck := rfl

/-- **The lowering of a unit at the flag** `fl`: the intake's decision at
the flag (`sourceCheckAt`), then `Lower.unit` at the flag. At `false` it
is `lower` (`lowerAt_false`). Its caller checks `WellTyped` first, as
`sourceCheckAt`'s does. -/
def lowerAt (fl : Bool) (p : Program) : Except CompileError Lc.Unit :=
  match sourceCheckAt fl p with
  | .ok () => Lower.unit Target.x86_64_linux p fl
  | .error e => .error e

theorem lowerAt_false : lowerAt false = lower := rfl

/-- What the intake's decision at the flag accepts: the source
predicates, `TypedAt` and `Scoped`. -/
theorem sourceCheckAt_ok {fl : Bool} {p : Program} (h : sourceCheckAt fl p = .ok ()) :
    (sourceRejectionsAt fl p).isEmpty = true ∧ Frontend.TypedAt fl p ∧ Proof.Progress.Scoped p := by
  unfold sourceCheckAt at h
  dsimp only at h
  split at h
  · rename_i hr
    split at h
    · rename_i ht
      rw [Bool.and_eq_true] at ht
      exact ⟨hr, ht.1, ht.2⟩
    · cases h
  · cases h

/-- What a successful lowering at the flag gives: the source predicates,
`TypedAt`, and the lowered unit. -/
theorem lowerAt_ok {fl : Bool} {p : Program} {U : Lc.Unit} (h : lowerAt fl p = .ok U) :
    (sourceRejectionsAt fl p).isEmpty = true ∧ Frontend.TypedAt fl p ∧
      Lower.unit Target.x86_64_linux p fl = .ok U := by
  unfold lowerAt at h
  split at h
  · rename_i hc
    exact ⟨(sourceCheckAt_ok hc).1, (sourceCheckAt_ok hc).2.1, h⟩
  · cases h

/-- A unit that lowers at the flag is `Scoped`. -/
theorem lowerAt_scoped {fl : Bool} {p : Program} {U : Lc.Unit} (h : lowerAt fl p = .ok U) :
    Proof.Progress.Scoped p := by
  unfold lowerAt at h
  split at h
  · rename_i hc
    exact (sourceCheckAt_ok hc).2.2
  · cases h

/-- What a successful lowering gives: the source predicates, `Typed`, and
the lowered unit. -/
theorem lower_ok {p : Program} {U : Lc.Unit} (h : lower p = .ok U) :
    (sourceRejections p).isEmpty = true ∧ Frontend.Typed p ∧ Lower.unit Target.x86_64_linux p = .ok U := by
  unfold lower at h
  split at h
  · rename_i hc
    exact ⟨(sourceCheck_ok hc).1, (sourceCheck_ok hc).2.1, h⟩
  · cases h

/-- A unit that lowers, at either flag, has no string literals (the
`slice.string` guard of `Slice.checkAt fl`). -/
theorem lower_strings {fl : Bool} {p : Program} {U : Lc.Unit} (h : lowerAt fl p = .ok U) : p.strings = #[] := by
  have hs := congrArg Array.size (Array.isEmpty_iff.1 (lowerAt_ok h).1)
  unfold sourceRejectionsAt at hs
  simp only [Array.size_append, List.size_toArray, List.length_nil] at hs
  have hc : (Frontend.Slice.checkAt fl p).isEmpty = true := by
    rw [Array.isEmpty_iff, ← Array.size_eq_zero_iff]; omega
  cases hp : p.strings.isEmpty
  · unfold Frontend.Slice.checkAt at hc
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hc
    have := congrArg Array.size (Array.isEmpty_iff.1 hc)
    simp only [Array.size_append, List.size_toArray, List.length_singleton, List.length_nil] at this
    omega
  · exact Array.isEmpty_iff.1 hp

/-- Units that lower, at either flag, have no string literals, so their
startup memories have no blocks of them (`C.Linked.strs`,
`C.InitMem.strs`). -/
theorem strs_nil_of_lower {fl : Bool} {T : Target} {pf : Nat → C.Profile} {ps : List Program} {us : List Lc.Unit}
    (h : ps.mapM (lowerAt fl) = .ok us) :
    (⟨T, ps, pf⟩ : C.Linked).strs = [] := by
  have hall : ∀ p ∈ ps, p.strings = #[] := by
    have hpw := forall₂_of_mapM h
    clear h
    induction hpw with
    | nil => intro p hp; cases hp
    | cons hab _ ih =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact lower_strings hab
      · exact ih p hp
  unfold C.Linked.strs
  rw [List.flatMap_eq_nil_iff]
  intro y hy
  have hm : y.1 ∈ ps := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hy)
  simp [hall _ hm]

theorem lower_syms_unit {fl : Bool} {p : Program} {U : Lc.Unit} (h : lowerAt fl p = .ok U) :
    U.syms = Lower.unitRefs p :=
  unit_syms (lowerAt_ok h).2.2

/-! ### The symbols of linked units -/

theorem flatMap_zipIdx_syms {fl : Bool} :
    ∀ {ps : List Program} {us : List Lc.Unit}, Pw (fun p U => lowerAt fl p = .ok U) ps us →
      ∀ n, (us.zipIdx n).flatMap (fun (U, u) => U.syms.map (Lc.symOfRef u)) =
        (ps.zipIdx n).flatMap (fun (P, u) => C.unitSyms u P)
  | [], [], .nil, _ => rfl
  | p :: ps, U :: us, .cons h hs, n => by
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [flatMap_zipIdx_syms hs (n + 1), lower_syms_unit h, unitRefs_syms]

/-- **The linked lowered units have the C units' symbols, in order.** -/
theorem lower_syms {T : Target} {pf : Nat → C.Profile} {fl : Bool} {ps : List Program} {us : List Lc.Unit}
    (h : ps.mapM (lowerAt fl) = .ok us) :
    Lc.syms us = (⟨T, ps, pf⟩ : C.Linked).syms := by
  unfold Lc.syms C.Linked.syms
  congr 1
  exact flatMap_zipIdx_syms (forall₂_of_mapM h) 0

/-! ### Resolution -/

/-- A reference the lowering makes to the global `s` of unit `u`, declared
there with linkage `l`, resolves to the block the C semantics gives `s`
(`C.Linked.resolve`). -/
theorem resolve_refOfAt {T : Target} {pf : Nat → C.Profile} {fl : Bool} {ps : List Program} {us : List Lc.Unit}
    (h : ps.mapM (lowerAt fl) = .ok us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) {s : String} {l : Linkage} (hl : C.declLinkage P s = some l) :
    Lc.resolve us u (Lower.refOf s l) = (⟨T, ps, pf⟩ : C.Linked).resolve u s := by
  unfold Lc.resolve C.Linked.resolve C.Linked.blockOf
  simp only [hP, hl, Option.bind_some, symOfRef_refOf, lower_syms (T := T) (pf := pf) h]

theorem resolve_refOf {T : Target} {pf : Nat → C.Profile} {ps : List Program} {us : List Lc.Unit} (h : ps.mapM lower = .ok us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) {s : String} {l : Linkage} (hl : C.declLinkage P s = some l) :
    Lc.resolve us u (Lower.refOf s l) = (⟨T, ps, pf⟩ : C.Linked).resolve u s :=
  resolve_refOfAt (fl := false) h hP hl

/-! ### Functions -/

/-- The functions of a lowered unit: the lowerings of the definitions,
in order. -/
inductive FuncsOfAt (T : Target) (P : Program) (fl : Bool) : List FunctionDecl → List Lc.Func → Prop
  | nil : FuncsOfAt T P fl [] []
  | body {f b fn l fs} : f.body = some b → Lower.func T P f b fl = .ok fn → FuncsOfAt T P fl l fs →
      FuncsOfAt T P fl (f :: l) (fn :: fs)
  | decl {f l fs} : f.body = none → FuncsOfAt T P fl l fs → FuncsOfAt T P fl (f :: l) fs

/-- `FuncsOfAt` without the floats slice. -/
abbrev FuncsOf (T : Target) (P : Program) := FuncsOfAt T P false

/-- `l.filterMapM g = .ok r`, pointwise. -/
inductive FMRel {α β ε : Type} (g : α → Except ε (Option β)) : List α → List β → Prop
  | nil : FMRel g [] []
  | some {a b l r} : g a = .ok (some b) → FMRel g l r → FMRel g (a :: l) (b :: r)
  | none {a l r} : g a = .ok none → FMRel g l r → FMRel g (a :: l) r

theorem fmRel_of_filterMapM {α β ε : Type} {g : α → Except ε (Option β)} :
    ∀ {l : List α} {r : List β}, l.filterMapM g = .ok r → FMRel g l r
  | [], r, h => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | a :: l, r, h => by
    rw [List.filterMapM_cons] at h
    cases ha : g a with
    | error e => rw [ha] at h; cases h
    | ok o =>
      rw [ha] at h
      cases hl : l.filterMapM g with
      | error e =>
        cases o <;> (simp only [bind, Except.bind] at h; rw [hl] at h; cases h)
      | ok r' =>
        cases o with
        | none =>
          simp only [bind, Except.bind] at h; rw [hl] at h
          cases h
          exact .none ha (fmRel_of_filterMapM hl)
        | some b =>
          simp only [bind, Except.bind] at h; rw [hl] at h
          cases h
          exact .some ha (fmRel_of_filterMapM hl)

theorem funcsOf_of_filterMapM {T : Target} {P : Program} {fl : Bool} {l : List FunctionDecl} {fs : List Lc.Func}
    (h : l.filterMapM (fun f => match f.body with
        | some b => some <$> Lower.func T P f b fl
        | none => pure none) = .ok fs) : FuncsOfAt T P fl l fs := by
  have key : ∀ {l fs}, FMRel (fun f : FunctionDecl => match f.body with
        | some b => some <$> Lower.func T P f b fl
        | none => (pure none : Except CompileError (Option Lc.Func))) l fs → FuncsOfAt T P fl l fs := by
    intro l fs hr
    induction hr with
    | nil => exact .nil
    | @some f fn l fs hg _ ih =>
      cases hb : f.body with
      | none => simp only [hb, pure, Except.pure] at hg; cases hg
      | some b =>
        simp only [hb] at hg
        cases hf : Lower.func T P f b fl with
        | error e => rw [hf] at hg; cases hg
        | ok fn' =>
          rw [hf] at hg
          simp only [Functor.map, Except.map, Except.ok.injEq, Option.some.injEq] at hg
          subst hg
          exact .body hb hf ih
    | @none f l fs hg _ ih =>
      cases hb : f.body with
      | none => exact .decl hb ih
      | some b =>
        simp only [hb] at hg
        cases hf : Lower.func T P f b fl with
        | error e => rw [hf] at hg; cases hg
        | ok fn' => rw [hf] at hg; simp [Functor.map, Except.map] at hg
  exact key (fmRel_of_filterMapM h)

theorem bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {r : β} (h : (x >>= g) = .ok r) :
    ∃ a, x = .ok a ∧ g a = .ok r := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem func_name {T : Target} {P : Program} {fl : Bool} {f : FunctionDecl} {b : FunctionBody} {fn : Lc.Func}
    (h : Lower.func T P f b fl = .ok fn) : fn.name = Lower.refOf f.symbol f.linkage := by
  unfold Lower.func at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl

/-- The functions of a lowered unit. -/
theorem unit_funcs {T : Target} {P : Program} {fl : Bool} {U : Lc.Unit} (h : Lower.unit T P fl = .ok U) :
    FuncsOfAt T P fl P.functions.toList U.funcs := by
  unfold Lower.unit at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hf, h⟩ := bind_ok h
  cases h
  exact funcsOf_of_filterMapM hf

theorem find?_pos {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    (a :: l).find? p = some a := by simp [h]

theorem find?_neg {α : Type} {p : α → Bool} {a : α} {l : List α} (h : ¬ p a = true) :
    (a :: l).find? p = l.find? p := by simp [h]

theorem find_funcsOf {T : Target} {P : Program} {fl : Bool} {sym : String} {f : FunctionDecl} {b : FunctionBody} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs → l.find? (·.symbol == sym) = some f →
      f.body = some b → ∃ fn, fs.find? (·.name.name == sym) = some fn ∧ Lower.func T P f b fl = .ok fn
  | _, _, .nil, h, _ => by cases h
  | g :: l, fn :: fs, .body (b := bg) hb hf hr, h, hfb => by
    have hn := func_name hf
    by_cases hg : (g.symbol == sym) = true
    · rw [find?_pos (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      cases h
      rw [hb] at hfb; cases hfb
      refine ⟨fn, ?_, hf⟩
      rw [find?_pos (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg)]
    · rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      obtain ⟨fn', h1, h2⟩ := find_funcsOf hr h hfb
      refine ⟨fn', ?_, h2⟩
      rw [find?_neg (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg), h1]
  | g :: l, fs, .decl hb hr, h, hfb => by
    by_cases hg : (g.symbol == sym) = true
    · rw [find?_pos (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      cases h; rw [hb] at hfb; cases hfb
    · rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      exact find_funcsOf hr h hfb

theorem find_funcsOf' {T : Target} {P : Program} {fl : Bool} {sym : String} {fn : Lc.Func} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs → (l.map (·.symbol)).Nodup →
      fs.find? (·.name.name == sym) = some fn →
      ∃ f b, l.find? (·.symbol == sym) = some f ∧ f.body = some b ∧ Lower.func T P f b fl = .ok fn
  | _, _, .nil, _, h => by cases h
  | g :: l, fn' :: fs, .body (b := bg) hb hf hr, hnd, h => by
    have hn := func_name hf
    by_cases hg : (g.symbol == sym) = true
    · rw [find?_pos (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg)] at h
      cases h
      exact ⟨g, bg, find?_pos (p := fun x : FunctionDecl => x.symbol == sym) hg, hb, hf⟩
    · rw [find?_neg (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg)] at h
      obtain ⟨f, b, h1, h2, h3⟩ := find_funcsOf' hr (List.nodup_cons.mp hnd).2 h
      exact ⟨f, b, by rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg, h1], h2, h3⟩
  | g :: l, fs, .decl hb hr, hnd, h => by
    obtain ⟨f, b, h1, h2, h3⟩ := find_funcsOf' hr (List.nodup_cons.mp hnd).2 h
    by_cases hg : (g.symbol == sym) = true
    · exfalso
      have hm := List.mem_of_find?_eq_some h1
      have hs := List.find?_some h1
      simp only [beq_iff_eq] at hg hs
      have : g.symbol ∈ l.map (·.symbol) := by rw [hg, ← hs]; exact List.mem_map_of_mem hm
      exact (List.nodup_cons.mp hnd).1 this
    · exact ⟨f, b, by rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg, h1], h2, h3⟩

theorem pw_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ i : Nat, (l[i]? = none ∧ r[i]? = none) ∨
      ∃ a b, l[i]? = some a ∧ r[i]? = some b ∧ R a b
  | [], [], .nil, _ => .inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, .cons h _, 0 => .inr ⟨_, _, rfl, rfl, h⟩
  | _ :: _, _ :: _, .cons _ hs, i + 1 => by simpa using pw_getElem? hs i

/-- The profiles of the units `ps` (`C.Linked.profile`): each unit's
edition, which selects the library contracts the C semantics checks its
calls and their responses against. The lowering's proofs hold at every
assignment of profiles (`Lc` checks no library contract), so they take
it as an instance argument beside `ps` rather than pass it explicitly;
the composition supplies the units' own (`Lower.profilesOfUnits`). -/
class Profiles (ps : List Program) where
  profile : Nat → C.Profile

/-- The linked C units of the sources (`C.openLTS`'s argument), each at
its profile (`Profiles`). -/
abbrev srcL (ps : List Program) [Profiles ps] : C.Linked :=
  ⟨Target.x86_64_linux, ps, Profiles.profile ps⟩

/-- **A function block designates the lowering of the definition it
designates in the C semantics.** -/
theorem funcIn_of_funDefInAt {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM (lowerAt fl) = .ok us) {u : Nat}
    {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P d body fl = .ok fn := by
  unfold C.Linked.funDefIn at hd
  rcases pw_getElem? (forall₂_of_mapM h) u with ⟨h1, -⟩ | ⟨P, U, h1, h2, hl⟩
  · rw [h1] at hd; cases hd
  · rw [h1] at hd
    simp only at hd
    split at hd
    · rename_i f hf
      cases hb : f.body with
      | none => rw [hb] at hd; cases hd
      | some b =>
        rw [hb] at hd; cases hd
        obtain ⟨fn, h3, h4⟩ := find_funcsOf (unit_funcs (lowerAt_ok hl).2.2) hf hb
        exact ⟨P, fn, h1, by unfold Lc.funcIn; rw [h2]; exact h3, h4⟩
    · cases hd

/-- The converse, for `Typed` units (whose function symbols are
distinct). -/
theorem funDefIn_of_funcInAt {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM (lowerAt fl) = .ok us) {u : Nat}
    {sym : String} {fn : Lc.Func} (hf : Lc.funcIn us u sym = some fn) :
    ∃ P d body, ps[u]? = some P ∧ (srcL ps).funDefIn u sym = some (d, body) ∧
      Lower.func Target.x86_64_linux P d body fl = .ok fn := by
  unfold Lc.funcIn at hf
  rcases pw_getElem? (forall₂_of_mapM h) u with ⟨-, h2⟩ | ⟨P, U, h1, h2, hl⟩
  · rw [h2] at hf; cases hf
  · rw [h2] at hf
    simp only at hf
    have ht := (lowerAt_ok hl).2.1
    obtain ⟨f, b, h3, h4, h5⟩ := find_funcsOf' (unit_funcs (lowerAt_ok hl).2.2) ht.funcsNodup hf
    refine ⟨P, f, b, h1, ?_, h5⟩
    unfold C.Linked.funDefIn
    simp only [h1, h3, h4, Option.map_some]

/-! ### The declarations of the lowered units -/

/-- The declarations of a lowered unit are those of `Lower.unit`. -/
theorem unit_decls {T : Target} {P : Program} {U : Lc.Unit} {fl : Bool} (h : Lower.unit T P fl = .ok U) :
    U.decls = P.functions.toList.filterMap fun f =>
      if f.body.isNone && (C.usedSyms P).contains f.symbol then
        (Lower.sigOf? T f.type fl).map fun sig =>
          ({ name := Lower.refOf f.symbol f.linkage, sig, variadic := f.type.variadic } : Lc.FuncDecl)
      else none := by
  unfold Lower.unit at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- **Every external declaration of the lowered units is a prototyped C
declaration of its symbol, of its signature** (the premise of
`Proof.Common.extSigOK_of_extCallOK`): `Lower.unit` lowers the used
declarations, which `Typed` asks to be prototyped. -/
theorem decls_protoAt {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM (lowerAt fl) = .ok us) (sym : String) :
    ∀ ds ∈ us.map (·.decls), ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ (srcL ps).funDecls ⟨none, sym⟩, x.2.type.prototyped = true ∧
        Lower.sigOf? Target.x86_64_linux x.2.type fl = some d.sig ∧ d.variadic = x.2.type.variadic := by
  intro ds hds d hd hn
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hds
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hU
  rcases pw_getElem? (forall₂_of_mapM h) i with ⟨-, h2⟩ | ⟨P, U', h1, h2, hl⟩
  · rw [h2] at hi; cases hi
  · rw [h2] at hi; cases hi
    obtain ⟨-, ht, hu⟩ := lowerAt_ok hl
    rw [unit_decls hu] at hd
    simp only [List.mem_filterMap] at hd
    obtain ⟨f, hf, hfd⟩ := hd
    by_cases hc : (f.body.isNone && (C.usedSyms P).contains f.symbol) = true
    · simp only [hc, ite_true] at hfd
      obtain ⟨sig, hsig, rfl⟩ := Option.map_eq_some_iff.1 hfd
      simp only [Lower.refOf, SymRef.mk.injEq] at hn
      obtain ⟨rfl, hlk⟩ := hn
      have hlk' : f.linkage = .external := by revert hlk; cases f.linkage <;> decide
      simp only [Bool.and_eq_true] at hc
      have hp := ht.funcs f hf
      have hb : f.body = none := Option.isNone_iff_eq_none.1 hc.1
      rw [hb, hc.2] at hp
      refine ⟨(i, f), ?_, by simpa using hp, hsig, rfl⟩
      simp only [C.Linked.funDecls, C.Linked.unitsOf, List.mem_flatMap, List.mem_map, List.mem_filter]
      refine ⟨(i, P), ⟨(P, i), List.mk_mem_zipIdx_iff_getElem?.2 h1, rfl⟩, f, ⟨hf, ?_⟩, rfl⟩
      simp [C.symOf, hlk']
    · simp only [hc, Bool.false_eq_true, ite_false] at hfd
      simp at hfd

theorem funcIn_of_funDefIn {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us) {u : Nat}
    {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P d body = .ok fn :=
  funcIn_of_funDefInAt (fl := false) h hd

theorem funDefIn_of_funcIn {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us) {u : Nat}
    {sym : String} {fn : Lc.Func} (hf : Lc.funcIn us u sym = some fn) :
    ∃ P d body, ps[u]? = some P ∧ (srcL ps).funDefIn u sym = some (d, body) ∧
      Lower.func Target.x86_64_linux P d body = .ok fn :=
  funDefIn_of_funcInAt (fl := false) h hf

theorem decls_proto {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us) (sym : String) :
    ∀ ds ∈ us.map (·.decls), ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ (srcL ps).funDecls ⟨none, sym⟩, x.2.type.prototyped = true ∧
        Lower.sigOf? Target.x86_64_linux x.2.type = some d.sig ∧ d.variadic = x.2.type.variadic :=
  decls_protoAt (fl := false) h sym

end VerifiedCC.Proof.Lower
