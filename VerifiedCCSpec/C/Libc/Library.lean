/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Step

/-!
# Contract libraries

A **contract library** (PLAN.md milestone 14, *Contract libraries*;
#238) is a set of contracts (`C.Contract`, `VerifiedCCSpec/C/Env.lean`)
for functions that one header, or a set of headers, declares. The
library carries the headers' elaboration: the header-only translation
unit (`Library.header`, a `LeanCFrontend.Ast.Program`, the unit the
pinned frontend elaborates from a file that only includes the headers).
Its composite and enumeration tables are the library's own **type
table**, and its function declarations are the ones each contract is
checked against.

* **Checked** (`Library.check`): each entry gives its function's type
  in the library's table (`Entry.ty`); the header declares the
  function, with external linkage; the entry's type is compatible with
  that declaration (`funCompat`, C17 6.7.6.3p15, in the one table) and
  has a prototype; and the entry leaves `Contract.type` empty, since its
  type is installed only by rebasing (below). Entries have distinct
  symbols.
* **Disjoint** (`Disjoint`): libraries composed into one environment
  have no symbol in common, so each symbol has at most one contract.
* **Rebased** (`Library.rebase`): `Contract.type` names structure,
  union and enumerated types by their index in a unit's tables, and
  `ExtDefOK` (`VerifiedCCSpec/C/Step.lean`) reads it in the tables of a
  unit of the linked program, its home. So installing a contract
  translates its type into a home unit's indices, and checks that the
  translation is the same type: the library's type and the installed one
  are compatible across the two tables (`Linked.CompatTy` of the link
  with the header appended as one more unit, `Linked.withLib`), each
  structure or union compared member by member (`CompMatch`, by a
  decidable check of a relation between the two tables' entries,
  `compRelB`), and each enumerated type by its constants
  (`Linked.enumRel`). The home is the first unit in which this succeeds
  and whose tables make the type's by-value parameters and result
  complete (`byValComplete`, as `ExtDefOK` asks). A type that names no
  structure, union or enumerated type is the same in every unit's
  tables, so its home is unit 0, as `Libc.putchar` fixes it.
* **Agreeing declarations** (`Library.declsAgree`): every unit's
  declaration of the function is compatible with the library's type,
  across the two tables. `ExtDefOK` compares each unit's declaration
  with the installed home type only, and compatibility is not
  transitive: a home unit with an incomplete `struct _IO_FILE` is
  compatible with a unit that completes that tag with other members,
  which glibc's `struct _IO_FILE` is not (C17 6.2.7p1-2).

**Building an environment** (`build`): from libraries that are each
checked and pairwise disjoint, for the linked program `L`, every entry
whose function some unit declares with external linkage
(`L.funDecls ⟨none, sym⟩` is not empty) is installed with its rebased
type, provided every unit's declaration agrees. A call of an external
function designates its function block (`CallStep.external`), which a
symbol has only if some unit uses it (`Linked.syms`), and a unit uses
only a function it declares (an implicit declaration at a call is
recorded too), so the installed entries include every one a call can
reach. If such an entry has no home, or a declaration disagrees, the
build fails (`none`): the contract is never installed with an empty
`Contract.type`, which would let a call find a definition of any type
(`ExtDefOK`). PLAN.md's combined type table, for a contract whose
type no unit has, is #1123; until it lands, such a program is refused.
An entry whose function no unit declares is not installed (its symbol
gets `Contract.any`): no call can reach it.

**A unit that defines a library symbol.** If a unit defines, with
external linkage, a function or an object whose name is an entry's
symbol (a program with its own `strlen` or `putchar`), the build fails.
The library's entries are the standard library's functions, whose names
are reserved for use as identifiers with external linkage (C17
7.1.3p1), and defining one is undefined (7.1.3p2), which the semantics
does not otherwise detect: its calls of the symbol would resolve to the
unit's definition (`Linked.resolve`, not `CallStep.external`), and no
contract would be consulted. Refusing is the stricter choice and keeps
the environment from claiming a library function the program replaced
(with glibc linked statically, the link has two definitions; dynamically,
the unit's interposes on the library's).

**Unions.** A union's members correspond in any order
(`MembersCorrespond`); the check tries every assignment (`matchUnion`),
which is exact.

*Trust.* This module is trusted specification: the contracts a reader
of a statement over `build` trusts are the libraries' entries, their
header units, and these definitions. The proofs in this file show that
an accepted rebasing has the properties above (`rebase_sound`,
`declsAgree_sound`); they do not show that a failed one could not have
succeeded (the check is sound, not complete: a home whose first
same-tag file-scope entry is not the compatible one is not found).
-/

namespace VerifiedCC.C.Libc

open LeanCFrontend LeanCFrontend.Ast

/-- One contract of a library: the function `sym`, its type `ty` in the
library's type table (with `knr` for an old-style definition, as
`Contract.knr`), and its contract, whose `type` stays `none` until it
is installed (`Library.install`). -/
structure Entry where
  sym : String
  ty : FunType
  knr : Bool := false
  contract : Contract

/-- A contract library: the header-only unit whose tables and
declarations are the library's (module documentation), and its
entries. -/
structure Library where
  header : Program
  entries : List Entry

/-- The header's declaration of the function `sym` with external
linkage, if it has one: its type. -/
def Library.decl? (lib : Library) (sym : String) : Option FunType :=
  (lib.header.functions.toList.find? fun f => f.symbol == sym && f.linkage == .external).map (·.type)

/-- **The library is checked** (module documentation): distinct
symbols; each entry's type is prototyped and compatible with the
header's declaration of the function, in the library's table; and no
entry sets `Contract.type` itself. -/
def Library.check (lib : Library) : Bool :=
  (lib.entries.map (·.sym)).Nodup &&
    lib.entries.all fun e =>
      e.ty.prototyped && e.contract.type.isNone &&
        (lib.decl? e.sym).any fun d => funCompat d e.ty

/-- **Disjoint libraries**: no symbol has entries in two of them, or two
in one. -/
def Disjoint (libs : List Library) : Bool :=
  (libs.flatMap fun lib => lib.entries.map (·.sym)).Nodup

/-! ### The types a library type names -/

mutual
/-- The composite-table indices a type names (structures and unions),
directly or through pointers, arrays and function types; not through
the members of the composites themselves (`closeComps`). -/
def tyComps : CType → List Nat
  | .composite c => [c]
  | .pointer q => qtComps q
  | .array q _ => qtComps q
  | .function f => funComps f
  | .atomic b _ _ => tyComps b
  | _ => []
  termination_by structural t => t

def qtComps : QualType → List Nat
  | .mk t _ _ => tyComps t
  termination_by structural q => q

def funComps : FunType → List Nat
  | .mk r ps _ _ => qtComps r ++ paramsComps ps
  termination_by structural f => f

def paramsComps : List QualType → List Nat
  | [] => []
  | q :: qs => qtComps q ++ paramsComps qs
  termination_by structural qs => qs
end

/-- The composite-table indices reachable from `start` through members,
up to `fuel` rounds (enough when `fuel` is the table's size). Only
completeness depends on the fuel, not soundness: the checks below refuse
a relation that misses an index a member needs. -/
def closeComps (cs : Array Composite) : Nat → List Nat → List Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    let nxt := dedup (acc ++ acc.flatMap fun i =>
      match cs[i]? with
      | some c => c.members.toList.flatMap fun m => qtComps m.type
      | none => [])
    if nxt.length == acc.length then acc else closeComps cs fuel nxt

/-- The entry of table `cs` that a library composite `c` is translated
to: the first with the same tag and kind, declared at file scope and not
inside a function. An untagged composite has none (it cannot be named
across translation units by tag; such a type is refused). -/
def findComp (cs : Array Composite) (c : Composite) : Option Nat :=
  match c.tag with
  | none => none
  | some t => cs.toList.findIdx? fun c' => c'.tag == some t && c'.isUnion == c.isUnion && c'.fileScope && !c'.inFunction

/-- The entry of table `es` that a library enumeration `e` is translated
to: the first with the same tag, at file scope, that `enumMatch`es it.
An untagged one has none. -/
def findEnum (es : Array EnumInfo) (e : EnumInfo) : Option Nat :=
  match e.tag with
  | none => none
  | some _ => es.toList.findIdx? fun e' => e'.fileScope && enumMatch e e'

/-- The pairs of composite indices (library, unit) for those of the
composites `ids` of the library table `lcs` that have a translation in
the unit table `ucs` (`findComp`). One without a translation is left
out: a check that needs it then fails (`tyCompatIn` and `CompMatch` find
no related entry), and a type that names it has no rebasing
(`tyRebase`). -/
def compPairs (lcs ucs : Array Composite) (ids : List Nat) : List (Nat × Nat) :=
  ids.filterMap fun i => do
    let c ← lcs[i]?
    let j ← findComp ucs c
    pure (i, j)

/-- The relation `pairs` as `tyCompatIn` takes it. -/
def relOf (pairs : List (Nat × Nat)) (a b : Nat) : Bool := pairs.contains (a, b)

mutual
/-- A library type translated through `σ` (composites) and `τ`
(enumerations): `none` if it names an index either map lacks. -/
def tyRebase (σ τ : Nat → Option Nat) : CType → Option CType
  | .composite c => (σ c).map .composite
  | .enum e => (τ e).map .enum
  | .pointer q => (qtRebase σ τ q).map .pointer
  | .array q n => (qtRebase σ τ q).map (.array · n)
  | .function f => (funRebase σ τ f).map .function
  | .atomic b sz al => (tyRebase σ τ b).map (.atomic · sz al)
  | t => some t
  termination_by structural t => t

def qtRebase (σ τ : Nat → Option Nat) : QualType → Option QualType
  | .mk t q w => (tyRebase σ τ t).map (.mk · q w)
  termination_by structural q => q

def funRebase (σ τ : Nat → Option Nat) : FunType → Option FunType
  | .mk r ps v p => do
    let r' ← qtRebase σ τ r
    let ps' ← paramsRebase σ τ ps
    pure (.mk r' ps' v p)
  termination_by structural f => f

def paramsRebase (σ τ : Nat → Option Nat) : List QualType → Option (List QualType)
  | [] => some []
  | q :: qs => do
    let q' ← qtRebase σ τ q
    let qs' ← paramsRebase σ τ qs
    pure (q' :: qs')
  termination_by structural qs => qs
end

/-! ### Deciding compatibility across two tables -/

/-- The ways to take one element out of a list: each element with the
rest, in order. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map fun (x, r) => (x, a :: r)

theorem perm_of_mem_picks {α : Type} : ∀ {l : List α} {x : α} {r : List α}, (x, r) ∈ picks l → (x :: r).Perm l
  | [], _, _, h => by simp [picks] at h
  | a :: l, x, r, h => by
    simp only [picks, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨hx, hr⟩ | ⟨⟨x', r'⟩, hm, hx, hr⟩
    · subst hx hr; exact List.Perm.refl _
    · subst hx hr; exact (List.Perm.swap x' a r').symm.trans (List.Perm.cons a (perm_of_mem_picks hm))

/-- The members `ms` of a union correspond one to one to `ms'`
(`MembersCorrespond`), decided by trying every assignment. -/
def matchUnion (R : Nat → Nat → Bool) (E : EnumCmp) : List Member → List Member → Bool
  | [], ms' => ms'.isEmpty
  | m :: ms, ms' => (picks ms').any fun (x, r) => memberMatch R E m x && matchUnion R E ms r

theorem membersCorrespond_of_matchUnion {R : Nat → Nat → Bool} {E : EnumCmp} :
    ∀ {ms ms' : List Member}, matchUnion R E ms ms' = true → MembersCorrespond R E ms ms'
  | [], ms', h => by
    simp only [matchUnion, List.isEmpty_iff] at h
    subst h; exact ⟨[], List.Perm.refl _, rfl, rfl⟩
  | m :: ms, ms', h => by
    simp only [matchUnion, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨x, r⟩, hp, hx, hr⟩ := h
    obtain ⟨σ, hσ, hlen, hall⟩ := membersCorrespond_of_matchUnion hr
    refine ⟨x :: σ, (List.Perm.cons x hσ).trans (perm_of_mem_picks hp), by simp [hlen], ?_⟩
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨hx, hall⟩

/-- `CompMatch`, decided (`compMatchB_sound`). -/
def compMatchB (R : Nat → Nat → Bool) (E : EnumCmp) (c c' : Composite) : Bool :=
  c.tag == c'.tag && c.isUnion == c'.isUnion &&
    (!(c.complete && c'.complete) ||
      (c.size == c'.size && c.align == c'.align &&
        (if c.isUnion then matchUnion R E c.members.toList c'.members.toList
         else c.members.size == c'.members.size &&
           (c.members.toList.zip c'.members.toList).all fun mm => memberMatch R E mm.1 mm.2)))

theorem compMatchB_sound {R : Nat → Nat → Bool} {E : EnumCmp} {c c' : Composite}
    (h : compMatchB R E c c' = true) : CompMatch R E c c' := by
  simp only [compMatchB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨htag, hu⟩, hc⟩ := h
  refine ⟨htag, hu, fun hcc => ?_⟩
  rcases hc with hc | ⟨⟨hs, ha⟩, hm⟩
  · rw [hcc] at hc; exact absurd hc (by decide)
  · refine ⟨hs, ha, ?_⟩
    split
    · next hun => simp only [hun, ite_true] at hm; exact membersCorrespond_of_matchUnion hm
    · next hun =>
      simp only [hun, ite_false, Bool.false_eq_true] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact hm

/-- `CompRel` of the relation `relOf pairs`, decided: each pair's
entries exist in units `u₁`' and `u₂`'s tables and match
(`compRelB_sound`). -/
def compRelB (L : Linked) (u₁ u₂ : Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun (a, b) =>
    match (L.comps u₁)[a]?, (L.comps u₂)[b]? with
    | some c, some c' => compMatchB (relOf pairs) (L.enumRel u₁ u₂) c c'
    | _, _ => false

theorem compRelB_sound {L : Linked} {u₁ u₂ : Nat} {pairs : List (Nat × Nat)}
    (h : compRelB L u₁ u₂ pairs = true) : L.CompRel u₁ u₂ (relOf pairs) := by
  intro a b hab
  simp only [relOf, List.contains_iff_mem] at hab
  have := List.all_eq_true.mp h (a, b) hab
  try dsimp only at this
  split at this
  · next c c' h₁ h₂ => exact ⟨c, c', h₁, h₂, compMatchB_sound this⟩
  · exact absurd this (by decide)

/-- Compatibility of `t₁` in unit `u₁` with `t₂` in unit `u₂` through
the relation `pairs`, decided: `pairs` is a compatibility relation
(`compRelB`), the units differ (so `CompatBy`'s same-unit condition is
vacuous), and the types are compatible through it. -/
def compatB (L : Linked) (u₁ u₂ : Nat) (pairs : List (Nat × Nat)) (t₁ t₂ : CType) : Bool :=
  u₁ != u₂ && compRelB L u₁ u₂ pairs && tyCompatIn (relOf pairs) (L.enumRel u₁ u₂) t₁ t₂

theorem compatB_sound {L : Linked} {u₁ u₂ : Nat} {pairs : List (Nat × Nat)} {t₁ t₂ : CType}
    (h : compatB L u₁ u₂ pairs t₁ t₂ = true) : L.CompatTy u₁ u₂ t₁ t₂ := by
  simp only [compatB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hne, hrel⟩, hty⟩ := h
  exact ⟨relOf pairs, compRelB_sound hrel, fun heq => absurd heq hne, hty⟩

/-! ### Rebasing -/

/-- The link `L` with the library's header unit appended, as unit
`L.units.length`: the setting in which a library type and a unit's type
are compared (`Linked.CompatTy` across their tables). -/
def _root_.VerifiedCC.C.Linked.withLib (L : Linked) (lib : Library) : Linked :=
  { L with units := L.units ++ [lib.header] }

/-- The composite pairs (library, unit `u`) for the composites the
entry's type reaches that have a translation (`compPairs`). -/
def Library.pairsIn (lib : Library) (L : Linked) (e : Entry) (u : Nat) : List (Nat × Nat) :=
  let lcs := lib.header.composites
  compPairs lcs (L.comps u) (closeComps lcs lcs.size (dedup (funComps e.ty)))

/-- The entry's type rebased into unit `h`'s tables, if that translation
exists and is checked compatible with the library's type across the
two tables (`compatB` in `L.withLib lib`), with complete by-value
parameters and result in `h` (`byValComplete`). -/
def Library.homeType (lib : Library) (L : Linked) (e : Entry) (h : Nat) : Option FunType := do
  let pairs := lib.pairsIn L e h
  let t ← funRebase (fun i => pairs.lookup i) (fun i => (lib.header.enums[i]?).bind (findEnum (L.enums h))) e.ty
  if compatB (L.withLib lib) L.units.length h pairs (.function e.ty) (.function t) &&
      t.prototyped && (t.ret :: t.params).all (fun q => byValComplete (L.comps h) (L.enums h) q.ty) then
    some t
  else none

/-- **The home and the rebased type of an entry**: the first unit of `L`
whose tables host the type (`homeType`). -/
def Library.rebase (lib : Library) (L : Linked) (e : Entry) : Option (Nat × FunType) :=
  (List.range L.units.length).findSome? fun h => (lib.homeType L e h).map (h, ·)

/-- **Every unit's declaration of the entry's function agrees** with the
library's type, across the two tables. -/
def Library.declsAgree (lib : Library) (L : Linked) (e : Entry) : Bool :=
  (L.funDecls ⟨none, e.sym⟩).all fun d =>
    compatB (L.withLib lib) L.units.length d.1 (lib.pairsIn L e d.1) (.function e.ty) (.function d.2.type)

/-- The entry's contract with its rebased type `(h, t)` installed. -/
def Entry.install (e : Entry) (h : Nat) (t : FunType) : Contract :=
  { e.contract with type := some (h, t), knr := e.knr }

/-- The units' tables are unchanged by appending the library. -/
theorem Linked.withLib_comps {L : Linked} {lib : Library} {u : Nat} (hu : u < L.units.length) :
    (L.withLib lib).comps u = L.comps u := by
  simp [Linked.withLib, Linked.comps, List.getElem?_append_left hu]

theorem Linked.withLib_enums {L : Linked} {lib : Library} {u : Nat} (hu : u < L.units.length) :
    (L.withLib lib).enums u = L.enums u := by
  simp [Linked.withLib, Linked.enums, List.getElem?_append_left hu]

/-- **What an accepted rebasing gives**: the home is a unit of `L`; the
installed type is prototyped and compatible with the library's type
across the library's and the home's tables; and its by-value parameters
and result are complete in the home (as `ExtDefOK` requires). -/
theorem Library.rebase_sound {lib : Library} {L : Linked} {e : Entry} {h : Nat} {t : FunType}
    (hr : lib.rebase L e = some (h, t)) :
    h < L.units.length ∧ t.prototyped = true ∧
      (L.withLib lib).CompatTy L.units.length h (.function e.ty) (.function t) ∧
      (t.ret :: t.params).all (fun q => byValComplete (L.comps h) (L.enums h) q.ty) = true := by
  simp only [Library.rebase, List.findSome?_eq_some_iff] at hr
  obtain ⟨l₁, h', l₂, hrange, hsome, -⟩ := hr
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hsome
  obtain ⟨t', ht', rfl, rfl⟩ := hsome
  have hmem : h' ∈ List.range L.units.length := by rw [hrange]; simp
  refine ⟨List.mem_range.mp hmem, ?_⟩
  simp only [Library.homeType, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht'
  obtain ⟨t₀, -, hif⟩ := ht'
  split at hif
  · next hc =>
    cases hif
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.2, compatB_sound hc.1.1, hc.2⟩
  · exact absurd hif (by simp)

/-- **What agreeing declarations give**: each unit's declaration of the
function is compatible with the library's type, across the two tables. -/
theorem Library.declsAgree_sound {lib : Library} {L : Linked} {e : Entry} (ha : lib.declsAgree L e = true) :
    ∀ d ∈ L.funDecls ⟨none, e.sym⟩,
      (L.withLib lib).CompatTy L.units.length d.1 (.function e.ty) (.function d.2.type) := by
  intro d hd
  exact compatB_sound (List.all_eq_true.mp ha d hd)

/-! ### Building an environment's contracts -/

/-- The installed contract of each entry of `lib` whose symbol a unit
declares (module documentation), or `none` if such an entry has no home,
a declaration disagrees, or a unit defines the symbol (as a function or
an object). An object that a unit only declares, with neither a definition
nor a tentative one, does not make the entry installed: no call can designate an object. -/
def Library.installFor (lib : Library) (L : Linked) : Option (List (String × Contract)) :=
  (lib.entries.filter fun e => !(L.funDecls ⟨none, e.sym⟩).isEmpty || !(L.objDefs ⟨none, e.sym⟩).isEmpty).mapM fun e => do
    -- A unit's own external definition of a library symbol (C17 7.1.3p2).
    if !(L.funDefs ⟨none, e.sym⟩).isEmpty || !(L.objDefs ⟨none, e.sym⟩).isEmpty then none else
    let (h, t) ← lib.rebase L e
    if lib.declsAgree L e then some (e.sym, e.install h t) else none

/-- **The contracts of the libraries `libs` for the linked program `L`**
(module documentation): `none` unless every library is checked, the
libraries are disjoint, and every declared entry is rebased with
agreeing declarations; then each declared entry's installed contract by its symbol,
and `Contract.any` for every other function. -/
def build (libs : List Library) (L : Linked) : Option (String → Contract) :=
  if libs.all Library.check && Disjoint libs then
    (libs.mapM fun (lib : Library) => lib.installFor L).map fun cs f => ((cs.flatten).lookup f).getD Contract.any
  else none

end VerifiedCC.C.Libc
