/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Std.Data.HashSet
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Commons
import VerifiedCCSpec.Frontend.Slice
-- Proved `@[csimp]` lemmas: the compiled calls of `Linked.syms` and `Linked.resolve` here run `SymsFast`'s.
import VerifiedCC.C.SymsFast
import Std.Data.TreeSet.Lemmas
import Std.Data.TreeMap

/-!
# The source units link: a decision procedure for `C.Linked.WF`

The refinement theorem (`Main.RefinesStatement`) has the premise that the
source units link, `C.Linked.WF` (C11 6.9p5, 6.2.7p2: one definition of
each symbol, compatible declarations across units, …). The driver's
post-link gate checks it of the units it compiled (`problem`), so that a
passing image check does not leave that premise silently false: two
units declaring `int a[4]` and defining `int a[1]` link with `ld` (the
names resolve) but not as C (PR 21's fourth review).

`wfCheck` checks it, field by field, and `wfCheck_sound` proves that it
is sound (`wfCheck L = true → L.WF`). It is not complete: a union's
correspondence of members is found greedily (`membersCorrB`), which can
miss one. This file is the driver's, not part
of the trusted base: what the theorem assumes is `C.Linked.WF` itself.
Its two checks beyond it are the gate's. `enumOK` (`enumUnitsOK`)
refuses members of enumerated types outside the slice, and complex and
atomic members, in the structures and unions a linked symbol's
declarations reach, as the intake does of the symbols a unit defines or
uses (`Slice.checkLinkReach`). `twinUnitsOK` refuses a function type
naming composites of two units that the link check does not find
compatible (`slice.fnptr-twin`; docs/TRUST.md section 4).
-/

namespace Driver.CLinkCheck

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- `C.DeclTypeOK`, decided. -/
def declTypeOKB (T : Target) (cs : Array Composite) (es : Array EnumInfo) (t : CType) : Bool :=
  (objSize T cs es t).isSome

theorem declTypeOKB_sound {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType}
    (h : declTypeOKB T cs es t = true) : DeclTypeOK T cs es t := h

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

/-! ### Compatibility across units, checked

`C.Linked.CompatBy` asks for a relation between two units' composite
tables that relates only member-by-member compatible entries. The
checker builds the candidate: the pairs of entries a parallel walk of
the two types meets where both name a structure or union (`tyPairs`),
closed under the pairs of their members' types (`closure`), and pruned
to the pairs that match (`prune`, `CompMatch` decided by `compMatchB`);
then checks that every pair in it matches, with the candidate for the
members' pairs, and within one unit that it relates each entry only to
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
  | .atomic a _ _, .atomic b _ _ => tyPairs a b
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

/-- The first member of `ns` that `f` accepts, and the others (after
`acc`, those passed over, reversed): tail-recursive, so a long search
takes no stack. -/
def pickGo (f : Member → Bool) (acc : List Member) : List Member → Option (Member × List Member)
  | [] => none
  | n :: ns => if f n then some (n, acc.reverse ++ ns) else pickGo f (n :: acc) ns

/-- The first member of `ns` that `f` accepts, and the others. -/
def pick (f : Member → Bool) (ns : List Member) : Option (Member × List Member) := pickGo f [] ns

theorem pickGo_sound {f : Member → Bool} :
    ∀ {ns acc : List Member} {m : Member} {r : List Member}, pickGo f acc ns = some (m, r) →
      (acc.reverse ++ ns).Perm (m :: r) ∧ f m = true
  | [], _, _, _, h => by simp [pickGo] at h
  | n :: ns, acc, m, r, h => by
    unfold pickGo at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.perm_middle, by assumption⟩
    · have := pickGo_sound h
      simpa using this

theorem pick_sound {f : Member → Bool} {ns : List Member} {m : Member} {r : List Member}
    (h : pick f ns = some (m, r)) : ns.Perm (m :: r) ∧ f m = true := by
  simpa using pickGo_sound h

/-- A one-to-one correspondence of `ms` to `pool` under `g`, after `acc`
(the members taken so far, reversed), found greedily: each member of
`ms` takes the first member left in `pool` that it matches.
Tail-recursive, so a union of many members takes no stack. -/
def corrGo (g : Member → Member → Bool) : List Member → List Member → List Member → Option (List Member)
  | acc, [], [] => some acc.reverse
  | _, [], _ :: _ => none
  | acc, m :: ms, pool => match pick (g m) pool with
    | some (n, rest) => corrGo g (n :: acc) ms rest
    | none => none

/-- A one-to-one correspondence of `ms` to `pool` under `g`, found
greedily (`corrGo`). -/
def corr (g : Member → Member → Bool) (ms pool : List Member) : Option (List Member) := corrGo g [] ms pool

theorem corrGo_sound {g : Member → Member → Bool} :
    ∀ {ms acc pool σ : List Member}, corrGo g acc ms pool = some σ →
      ∃ τ, σ = acc.reverse ++ τ ∧ τ.Perm pool ∧ ms.length = τ.length ∧
        (ms.zip τ).all (fun mm => g mm.1 mm.2) = true
  | [], acc, [], σ, h => by
    simp only [corrGo, Option.some.injEq] at h; subst h; exact ⟨[], by simp, .refl _, rfl, rfl⟩
  | [], _, _ :: _, _, h => by simp [corrGo] at h
  | m :: ms, acc, pool, σ, h => by
    unfold corrGo at h
    split at h
    · rename_i n rest hp
      obtain ⟨τ, rfl, hperm', hl, ha⟩ := corrGo_sound h
      obtain ⟨hperm, hn⟩ := pick_sound hp
      refine ⟨n :: τ, by simp, (hperm'.cons n).trans hperm.symm, by simp [hl], ?_⟩
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨hn, ha⟩
    · cases h

theorem corr_sound {g : Member → Member → Bool} {ms pool σ : List Member} (h : corr g ms pool = some σ) :
    σ.Perm pool ∧ ms.length = σ.length ∧ (ms.zip σ).all (fun mm => g mm.1 mm.2) = true := by
  obtain ⟨τ, hσ, h1, h2, h3⟩ := corrGo_sound h
  simp only [List.reverse_nil, List.nil_append] at hσ
  subst hσ
  exact ⟨h1, h2, h3⟩

/-- A correspondence of a reordering `a` of `ms` to `b` gives one of `ms`
itself, to a reordering of `b`. -/
theorem corr_of_perm {g : Member → Member → Bool} {ms a : List Member} (hp : ms.Perm a) :
    ∀ {b : List Member}, a.length = b.length → (a.zip b).all (fun mm => g mm.1 mm.2) = true →
      ∃ σ, σ.Perm b ∧ ms.length = σ.length ∧ (ms.zip σ).all (fun mm => g mm.1 mm.2) = true := by
  induction hp with
  | nil => intro b hl _; exact ⟨b, .refl _, hl, by simp⟩
  | cons x _ ih =>
    intro b hl ha
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true] at hl ha
      obtain ⟨σ, hσ, hl', ha'⟩ := ih hl ha.2
      exact ⟨y :: σ, hσ.cons y, by simp [hl'], by simp [ha.1, ha']⟩
  | swap x y l =>
    intro b hl ha
    match b, hl, ha with
    | p :: q :: b, hl, ha =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ha
      refine ⟨q :: p :: b, .swap p q b, by simpa using hl, ?_⟩
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨ha.2.1, ha.1, ha.2.2⟩
  | trans _ _ ih₁ ih₂ =>
    intro b hl ha
    obtain ⟨σ₁, hσ₁, hl₁, ha₁⟩ := ih₂ hl ha
    obtain ⟨σ, hσ, hl', ha'⟩ := ih₁ hl₁ ha₁
    exact ⟨σ, hσ.trans hσ₁, hl', ha'⟩

/-- The C qualifiers of a member's type, which `C.memberMatch` compares
(`Quals.cvr`: an aligned typedef's alignment takes no part). -/
def qualKey : QualType → String
  | .mk _ q _ => s!"{q.const}:{q.volatile}:{q.restrict}"

/-- The key of a type that is not a structure or union: the type, but of
an enumerated type its tag, which compatible ones share, or for one
without a tag its constants, which compatible ones share too (the
tables' indices being the units' own), and of an atomic type its
non-atomic type (the recorded size and alignment take no part in
compatibility). With `ik`, a complete enumerated type's key is its
compatible integer type's instead (C17 6.7.2.2p4), which that integer
type and every enumerated type compatible with it (`enumMatch`) share:
the key then cannot tell two enumerated types apart, but matches one
with its integer type (`compMatchB` tries both). -/
def scalarTyKey (es : Array EnumInfo) (ik : Bool) : CType → String
  | .enum i => match es[i]? with
    | some e => if ik && e.complete then reprStr (CType.int e.compatible) else "enum " ++ (match e.tag with
      | some t => t
      | none => reprStr (e.enumerators.toList.mergeSort fun a b => decide (a.1 ≤ b.1)))
    | none => "enum "
  | .atomic b _ _ => "_Atomic " ++ scalarTyKey es ik b
  | t => reprStr t

/-- The entry an unnamed member of structure or union type holds, and
whether it is atomic (`_Atomic struct { ... };`). -/
def heldComp : CType → Option (Bool × Nat)
  | .composite j => some (false, j)
  | .atomic (.composite j) _ _ => some (true, j)
  | _ => none

/-- The layout key of an unnamed member that is not a structure or
union (an unnamed bit-field), with `es` its unit's enumerated types: its
layout, which `C.memberMatch` compares (not its recorded alignment), its qualifiers and its type
(`unsigned long` and `unsigned long long` share a layout and are not
compatible; `scalarTyKey`, `ik` as there). It starts with `#`. -/
def scalarKey (es : Array EnumInfo) (ik : Bool) (m : Member) : String :=
  let bf := match m.bitField with
    | some b => s!"{b.unitOffset}:{b.unitSize}:{b.bitPos}:{b.width}:{b.signed}"
    | none => ""
  s!"#{m.offset}:{bf}:{scalarTyKey es ik m.type.ty}:{qualKey m.type}"

/-- The shape key of entry `c` held as an unnamed member `m`: its kind,
size and alignment (not whether `packed` was written, which
`C.CompMatch` does not compare), and the member's offset and qualifiers
(not its recorded alignment, which `C.memberMatch` does not compare;
`%`-prefixed). -/
def shapeKey (c : Composite) (m : Member) : String :=
  s!"%{c.isUnion}:{c.size}:{c.align}:{m.offset}:{qualKey m.type}"

/-- The canonical key of entry `i`, `depth` levels down, the keys found
so far kept (`memo`, so that each entry's is built once): the key of
each member, in order for a structure and sorted for a union (whose
members correspond in any order); a named member's key is its name, an
unnamed bit-field's its `scalarKey`, and an unnamed structure or union's
its `shapeKey` and, in braces, the hash of its own canonical key
(`@`-prefixed if atomic), so that a key's length is its entry's own
members', not its descendants'. Equal keys give equal hashes, so
compatible members still have one key; two whose keys differ but whose
hashes collide could share a key, which can only lose a
correspondence (the check refuses), never accept a wrong one. Unnamed members
are held by value, so no entry is its own unnamed member, and the
table's size is depth enough. A name has no comma, brace, `@`, `#` nor `%`. -/
def canonKey (cs : Array Composite) (es : Array EnumInfo) :
    Nat → Nat → StateM (Std.TreeMap Nat String compare) String
  | 0, _ => pure ""
  | depth + 1, i => do
    match (← get).get? i with
    | some k => pure k
    | none =>
      match cs[i]? with
      | none => pure ""
      | some c =>
        let ks ← c.members.toList.mapM fun m => match m.name, heldComp m.type.ty with
          | some n, _ => pure n
          | none, some (isAt, j) => do
            let k ← canonKey cs es depth j
            pure ((if isAt then "@" else "") ++ (match cs[j]? with | some d => shapeKey d m | none => "") ++
              "{" ++ toString (hash k) ++ "}")
          | none, none => pure (scalarKey es false m)
        let k := ",".intercalate (if c.isUnion then ks.mergeSort fun a b => decide (a ≤ b) else ks)
        modify (·.insert i k)
        pure k

/-- A unit's tables, with the canonical key of each composite entry
(`canonKey`), built when first asked for (only a union whose members are
not written alike asks) and then kept for the whole link check
(`keyCache`). -/
structure UnitKeys where
  cs : Array Composite
  es : Array EnumInfo
  tab : Thunk (Array String)

instance : Inhabited UnitKeys := ⟨{ cs := #[], es := #[], tab := Thunk.pure #[] }⟩

/-- The tables `cs` and `es`, with their keys: of the entries some
unnamed member holds (the only ones `unnamedKey` asks for) and, through
`canonKey`, of the unnamed members they hold in turn. -/
def UnitKeys.of (cs : Array Composite) (es : Array EnumInfo) : UnitKeys :=
  { cs, es, tab := Thunk.mk fun _ =>
      let roots := cs.toList.flatMap fun c => c.members.toList.filterMap fun m =>
        if m.name.isNone then (heldComp m.type.ty).map (·.2) else none
      let memo := roots.foldl (fun memo i => ((canonKey cs es cs.size i).run memo).2) ∅
      (Array.range cs.size).map fun i => memo.getD i "" }

/-- The keys of each unit of `L`, for one link check. -/
def keyCache (L : Linked) : Array UnitKeys :=
  (L.units.map fun P => UnitKeys.of P.composites P.enums).toArray

/-- Unit `u`'s tables, with the keys of `KC` (the tables themselves read
from `L`, so that the check is sound whatever `KC` holds). -/
def unitKeys (KC : Array UnitKeys) (L : Linked) (u : Nat) : UnitKeys :=
  { (KC.getD u default) with cs := L.comps u, es := L.enums u }

/-- The key of an unnamed member: of one of structure or union type, its
shape and canonical key (`shapeKey`, `canonKey`); of another, its
`scalarKey`. Two members whose types are compatible mostly have one key
(their members correspond, by name or layout, recursively, unions' in
any order), but not always: an unnamed bit-field of an enumerated type
and one of its compatible integer type have one key only with `ik`, and
inside an unnamed structure or union never (`canonKey` records the tag).
Keys only guide the search: differing keys make it fail, so the check
refuses, which proves no incompatibility. Two unnamed members of one union with one key make the same
names accessible, so none (a union's member names are distinct): their
keys then record every member down to the bit-fields (of an enumerated
type, its tag only), and two with one key are alike, short of two
enumerated types of one tag (declared in different scopes), or with `ik`
(`scalarTyKey`) of any two of one compatible integer type. -/
def unnamedKey (K : UnitKeys) (ik : Bool) (m : Member) : String :=
  match heldComp m.type.ty with
  | some (isAt, j) =>
    (if isAt then "@" else "") ++ (match K.cs[j]? with | some d => shapeKey d m | none => "") ++ "{" ++
      K.tab.get.getD j "" ++ "}"
  | none => scalarKey K.es ik m

/-- The key a member of a union is sorted by: its name, or for an
unnamed one, its `unnamedKey`, the unnamed first. Members that
correspond mostly have equal keys (`unnamedKey` says when not). -/
def memberKey (K : UnitKeys) (ik : Bool) (m : Member) : Bool × String :=
  match m.name with
  | some n => (true, n)
  | none => (false, unnamedKey K ik m)

def keyLE (a b : Bool × String) : Bool :=
  (!a.1 && b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))

/-- `ms` sorted by `k`, each with its key, computed once. -/
def keyed (k : Member → Bool × String) (ms : List Member) : List ((Bool × String) × Member) :=
  (ms.map fun m => (k m, m)).mergeSort fun a b => keyLE a.1 b.1

/-- `ms` sorted by `k`. -/
def sortByKey (k : Member → Bool × String) (ms : List Member) : List Member :=
  (keyed k ms).map (·.2)

theorem sortByKey_perm (k : Member → Bool × String) (ms : List Member) : (sortByKey k ms).Perm ms := by
  have := (List.mergeSort_perm (ms.map fun m => (k m, m)) fun a b => keyLE a.1 b.1).map Prod.snd
  rw [List.map_map] at this
  simpa [sortByKey, keyed, Function.comp_def] using this

/-- `C.MembersCorrespond`, decided (soundly): the members in the order
written, or else a greedy correspondence (`corr`) of the members of each
sorted by key (`k`, `k'`: `memberKey`), when the sorted keys agree
(otherwise it fails; as members that correspond can have different
keys, `unnamedKey`, a failure does not show that there is none: the
check then refuses, soundly). A
member then meets the members of its key first in the pool, so the search
costs no scan of other keys; and members of one union with one key are
alike (`unnamedKey`), so taking the first loses no correspondence. -/
def membersCorrB (R : Nat → Nat → Bool) (E : EnumCmp) (k k' : Member → Bool × String) (ms ms' : List Member) : Bool :=
  (ms.length == ms'.length && (ms.zip ms').all fun mm => memberMatch R E mm.1 mm.2) ||
    (let s := keyed k ms
     let s' := keyed k' ms'
     s.map (·.1) == s'.map (·.1) && (corr (memberMatch R E) (s.map (·.2)) (s'.map (·.2))).isSome)

theorem membersCorrB_sound {R : Nat → Nat → Bool} {E : EnumCmp} {k k' : Member → Bool × String} {ms ms' : List Member}
    (h : membersCorrB R E k k' ms ms' = true) : MembersCorrespond R E ms ms' := by
  simp only [membersCorrB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hl, ha⟩ | h
  · exact ⟨ms', .refl _, hl, ha⟩
  · obtain ⟨-, h⟩ := h
    change (corr _ (sortByKey k ms) (sortByKey k' ms')).isSome = true at h
    cases hc : corr (memberMatch R E) (sortByKey k ms) (sortByKey k' ms') with
    | none => simp [hc] at h
    | some σs =>
      obtain ⟨hσs, hl, ha⟩ := corr_sound hc
      obtain ⟨σ, hσ, hl', ha'⟩ := corr_of_perm (sortByKey_perm k ms).symm hl ha
      exact ⟨σ, hσ.trans (hσs.trans (sortByKey_perm k' ms')), hl', ha'⟩

/-- `C.CompMatch`, decided (soundly), of entries of the tables `cs₁` and
`cs₂`. -/
def compMatchB (K₁ K₂ : UnitKeys) (R : Nat → Nat → Bool) (E : EnumCmp) (c c' : Composite) : Bool :=
  c.tag == c'.tag && c.isUnion == c'.isUnion &&
    (!(c.complete && c'.complete) ||
      (c.size == c'.size && c.align == c'.align &&
        if c.isUnion then
          membersCorrB R E (memberKey K₁ false) (memberKey K₂ false) c.members.toList c'.members.toList ||
            membersCorrB R E (memberKey K₁ true) (memberKey K₂ true) c.members.toList c'.members.toList
        else c.members.size == c'.members.size &&
          (c.members.toList.zip c'.members.toList).all fun mm => memberMatch R E mm.1 mm.2))

theorem compMatchB_sound {K₁ K₂ : UnitKeys} {R : Nat → Nat → Bool} {E : EnumCmp} {c c' : Composite}
    (h : compMatchB K₁ K₂ R E c c' = true) : CompMatch R E c c' := by
  simp only [compMatchB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨ht, hu⟩, h⟩ := h
  refine ⟨ht, hu, fun hc => ?_⟩
  rcases h with h | h
  · rw [hc] at h; cases h
  obtain ⟨⟨hs, ha⟩, hm⟩ := h
  refine ⟨hs, ha, ?_⟩
  split at hm
  · rename_i hun; simp only [hun, ↓reduceIte]
    rcases Bool.or_eq_true _ _ ▸ hm with hm | hm <;> exact membersCorrB_sound hm
  · rename_i hun; simp only [Bool.not_eq_true] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact hm

/-- Whether entries `a` and `b` can be compatible, from their own data
alone (`C.CompMatch` asks this and more): the same tag and kind, and if
both are complete, the same size, alignment and number of members, and
for structures the same member names in order. -/
def shallowOK (cs₁ cs₂ : Array Composite) (p : Nat × Nat) : Bool :=
  match cs₁[p.1]?, cs₂[p.2]? with
  | some c, some c' =>
    c.tag == c'.tag && c.isUnion == c'.isUnion &&
      (!(c.complete && c'.complete) ||
        (c.size == c'.size && c.align == c'.align && c.members.size == c'.members.size &&
          (c.isUnion || c.members.toList.map (·.name) == c'.members.toList.map (·.name))))
  | _, _ => false

/-- The pairs of entries the members of entries `a` and `b` lead to: of
the members `C.CompMatch` can make correspond. For a structure, the
members in order; for a union, the named members of one name (walked in
order when the names are, so that a union declared alike costs no
search, else looked up by name), and the unnamed ones in order, or
(`full`) those of one key (`unnamedKey`: their shapes and members,
recursively), in order within each key, and of one layout, of
entries that can be compatible (`shallowOK`). The members of one union
with one key are alike, so pairing them in order loses nothing, and no
pair is made of members that a key tells apart; `compatB` prunes the
candidate to the pairs that match. A pair of entries that cannot be
compatible (`shallowOK`) leads nowhere: it stays in the candidate, where
it fails (`pairOK`), but the types its members reach are not followed,
so two unrelated recursive types paired at one position cost one pair,
not the product of their sizes. -/
def memberPairs (K₁ K₂ : UnitKeys) (full : Bool) (p : Nat × Nat) : List (Nat × Nat) :=
  let cs₁ := K₁.cs
  let cs₂ := K₂.cs
  match cs₁[p.1]?, cs₂[p.2]? with
  | some c, some c' =>
    if !shallowOK cs₁ cs₂ p then [] else
    let ms := c.members.toList
    let ms' := c'.members.toList
    let inOrder := (ms.zip ms').flatMap fun mm => qtPairs mm.1.type mm.2.type
    if c.isUnion then
      let named :=
        if ms.length == ms'.length && (ms.zip ms').all (fun mm => mm.1.name == mm.2.name) then
          (ms.zip ms').flatMap fun mm => if mm.1.name.isSome then qtPairs mm.1.type mm.2.type else []
        else
          let byName : Std.TreeMap String (List Member) compare :=
            ms'.foldl (fun acc m' => match m'.name with
              | some n => acc.insert n (m' :: acc.getD n [])
              | none => acc) ∅
          ms.flatMap fun m => match m.name with
            | some n => (byName.getD n []).flatMap fun m' => qtPairs m.type m'.type
            | none => []
      let un := ms.filter (·.name.isNone)
      let un' := ms'.filter (·.name.isNone)
      named ++ if full then
          -- Only members whose types meet structures or unions lead to
          -- pairs (not unnamed bit-fields).
          let un := un.filter fun m => !(qtPairs m.type m.type).isEmpty
          let un' := un'.filter fun m => !(qtPairs m.type m.type).isEmpty
          let buckets (K : UnitKeys) (l : List Member) : Std.TreeMap String (List Member) compare :=
            l.foldr (fun m acc => let k := unnamedKey K false m; acc.insert k (m :: acc.getD k [])) ∅
          let byKey' := buckets K₂ un'
          (buckets K₁ un).foldl (fun acc k b => ((b.zip (byKey'.getD k [])).flatMap fun (m, m') =>
            if m.offset == m'.offset && m.bitField == m'.bitField then
              (qtPairs m.type m'.type).filter (shallowOK cs₁ cs₂)
            else []) ++ acc) []
        else (un.zip un').flatMap fun mm => qtPairs mm.1.type mm.2.type
    else inOrder
  | _, _ => []

/-- Pairs of entries, ordered lexicographically (for `PairSet`). -/
local instance : Ord (Nat × Nat) := lexOrd

/-- A set of pairs of entries: a balanced tree, which the kernel can
evaluate (StructsTests decides link checks with `decide +kernel`). -/
abbrev PairSet := Std.TreeSet (Nat × Nat) compare

/-- The pairs of `ps` not in `seen`, each once, and `seen` with them. -/
def fresh (seen : PairSet) (ps : List (Nat × Nat)) : PairSet × List (Nat × Nat) :=
  let r := ps.foldl (fun (acc : PairSet × List (Nat × Nat)) p =>
    if acc.1.contains p then acc else (acc.1.insert p, p :: acc.2)) (seen, [])
  (r.1, r.2.reverse)

/-- The pairs reachable from `frontier` through `memberPairs`, after
`acc` (whose pairs, with the frontier's, are `seen`), in at most
`rounds` rounds (each adds a pair not seen, so `K₁.cs.size * K₂.cs.size + 1`
rounds reach the closure of pairs of entries; a pair of no entries
leads nowhere). -/
def closure (K₁ K₂ : UnitKeys) (full : Bool) :
    Nat → PairSet → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc, frontier => acc ++ frontier
  | _ + 1, _, acc, [] => acc
  | rounds + 1, seen, acc, frontier@(_ :: _) =>
    let next := fresh seen (frontier.flatMap (memberPairs K₁ K₂ full))
    closure K₁ K₂ full rounds next.1 (frontier ++ acc) next.2

/-- The relation of a set of pairs. -/
def setRel (set : PairSet) (a b : Nat) : Bool := set.contains (a, b)


/-- The set of a candidate's pairs, which its relation (`setRel`) looks
up. Callers build it once and pass `setRel` of it: a relation defined by
the list alone would be compiled to a function of the list and the pair,
building the set at each lookup. -/
def candSet (cl : List (Nat × Nat)) : PairSet := Std.TreeSet.ofList cl compare

theorem setRel_candSet_mem {cl : List (Nat × Nat)} {a b : Nat}
    (h : setRel (candSet cl) a b = true) : (a, b) ∈ cl := by
  simpa [candSet, setRel, Std.TreeSet.contains_ofList] using h

/-- A pair of the candidate relation `R` matches (`C.CompMatch`, with
the units' relation `E` of enumerated types). -/
def pairOK (K₁ K₂ : UnitKeys) (R : Nat → Nat → Bool) (E : EnumCmp) (p : Nat × Nat) : Bool :=
  match K₁.cs[p.1]?, K₂.cs[p.2]? with
  | some c, some c' => compMatchB K₁ K₂ R E c c'
  | _, _ => false

/-- The candidate relation for the check `P`, from the pairs `init` its
types meet. -/
def candidate (K₁ K₂ : UnitKeys) (full : Bool) (init : List (Nat × Nat)) : List (Nat × Nat) :=
  let start := fresh ∅ init
  closure K₁ K₂ full (K₁.cs.size * K₂.cs.size + 1) start.1 [] start.2

/-- The pairs of `cl` that match under the relation of `cl`, repeated
until none is removed (at most one round per pair): compatibility is
the largest relation of matching pairs, so the pairs the candidate has
in excess (of unnamed union members that do not correspond) go. Those
of compatible entries stay unless the greedy correspondence of a union
(`membersCorrB`) is led astray by an excess pair: the check is sound,
not complete. -/
def prune (L : Linked) (u₁ u₂ : Nat) (K₁ K₂ : UnitKeys) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, cl => cl
  | n + 1, cl =>
    let cl' := cl.filter (pairOK K₁ K₂ (setRel (candSet cl)) (L.enumRel u₁ u₂))
    if cl'.length == cl.length then cl else prune L u₁ u₂ K₁ K₂ n cl'

/-- The pairs of the set `S` that match under the relation of `S`,
found by a worklist: each pair of `queue` is checked (`pairOK`) against
the pairs left, and one that fails goes, its parents (`parents`: the
pairs whose members lead to it) queued to be checked again; each pair is
checked once, and once more for each child removed, so a mismatch at the
end of a long chain costs one check per link. At most `fuel` checks. -/
def pruneWork (L : Linked) (u₁ u₂ : Nat) (K₁ K₂ : UnitKeys)
    (parents : Std.TreeMap (Nat × Nat) (List (Nat × Nat)) compare) :
    Nat → PairSet → List (Nat × Nat) → PairSet
  | 0, S, _ => S
  | _ + 1, S, [] => S
  | fuel + 1, S, p :: queue =>
    if !S.contains p then pruneWork L u₁ u₂ K₁ K₂ parents fuel S queue
    else if pairOK K₁ K₂ (setRel S) (L.enumRel u₁ u₂) p then pruneWork L u₁ u₂ K₁ K₂ parents fuel S queue
    else pruneWork L u₁ u₂ K₁ K₂ parents fuel (S.erase p) (parents.getD p [] ++ queue)

/-- The candidate `cl` pruned by the worklist (`pruneWork`, the parents
of a pair being the pairs whose `memberPairs` lead to it), then by
`prune`, which finds any pair the worklist kept that does not match
(a union's members may correspond otherwise than `memberPairs` pairs
them) and is usually done in one round. Only the pruned candidate's
check (`compatOf`) bears on soundness. -/
def pruneAll (L : Linked) (u₁ u₂ : Nat) (K₁ K₂ : UnitKeys) (full : Bool) (cl : List (Nat × Nat)) :
    List (Nat × Nat) :=
  let edges := cl.flatMap fun p => (memberPairs K₁ K₂ full p).map fun q => (q, p)
  let parents : Std.TreeMap (Nat × Nat) (List (Nat × Nat)) compare :=
    edges.foldl (fun acc (q, p) => acc.insert q (p :: acc.getD q [])) ∅
  let S := pruneWork L u₁ u₂ K₁ K₂ parents (cl.length + edges.length + 1) (candSet cl) cl
  let cl' := cl.filter S.contains
  prune L u₁ u₂ K₁ K₂ (cl'.length + 1) cl'

/-- The candidate `cl` (`candidate K₁ K₂ full`), pruned; within one
unit, of the pairs of an entry and itself. Only the candidate with
unnamed union members paired by key (`full`) can have pairs in excess to
prune; the other is checked in one pass, so that a mismatch deep in a
chain of structures is found at once. -/
def pruned (L : Linked) (u₁ u₂ : Nat) (K₁ K₂ : UnitKeys) (full : Bool) (cl : List (Nat × Nat)) :
    List (Nat × Nat) :=
  let cl := if u₁ == u₂ then cl.filter (fun p => p.1 == p.2) else cl
  if full then pruneAll L u₁ u₂ K₁ K₂ full cl else cl

/-- `C.Linked.CompatBy`, checked of a candidate `cl` (its relation built once). -/
def compatOf (L : Linked) (u₁ u₂ : Nat) (K₁ K₂ : UnitKeys) (cl : List (Nat × Nat)) (P : (Nat → Nat → Bool) → Bool) :
    Bool :=
  let R := setRel (candSet cl)
  cl.all (pairOK K₁ K₂ R (L.enumRel u₁ u₂)) && (u₁ != u₂ || cl.all fun p => p.1 == p.2) && P R

theorem compatOf_sound {L : Linked} {u₁ u₂ : Nat} {K₁ K₂ : UnitKeys} {cl : List (Nat × Nat)}
    {P : (Nat → Nat → Bool) → Bool} (hK₁ : K₁.cs = L.comps u₁) (hK₂ : K₂.cs = L.comps u₂)
    (h : compatOf L u₁ u₂ K₁ K₂ cl P = true) : L.CompatBy u₁ u₂ P := by
  unfold compatOf at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨setRel (candSet cl), fun a b hab => ?_, fun he a b hab => ?_, h3⟩
  · have hm : (a, b) ∈ cl := setRel_candSet_mem hab
    have := h1 _ hm
    unfold pairOK at this
    split at this
    · rename_i c c' hc hc'
      exact ⟨c, c', hK₁ ▸ hc, hK₂ ▸ hc', compMatchB_sound this⟩
    · cases this
  · have hm : (a, b) ∈ cl := setRel_candSet_mem hab
    rcases h2 with h2 | h2
    · exact absurd he h2
    · exact h2 _ hm

/-- `C.Linked.CompatBy`, checked (soundly): with the unnamed members of
unions paired in order, which costs nothing for unions declared alike;
failing that, and only if some union has unnamed members to pair
otherwise (the two candidates differ as sets of pairs, not merely in the
order they were found), with them paired by key (`memberPairs`), pruned,
for unions whose anonymous members are reordered. Each candidate is
built once: the in-order one is shared by its check and the comparison,
and the keyed one, built only when the first check fails, by the
comparison and its own check. -/
def compatB (KC : Array UnitKeys) (L : Linked) (u₁ u₂ : Nat) (init : List (Nat × Nat))
    (P : (Nat → Nat → Bool) → Bool) : Bool :=
  let K₁ := unitKeys KC L u₁
  let K₂ := unitKeys KC L u₂
  let pos := candidate K₁ K₂ false init
  compatOf L u₁ u₂ K₁ K₂ (pruned L u₁ u₂ K₁ K₂ false pos) P ||
    (let key := candidate K₁ K₂ true init
     (candSet key).toList != (candSet pos).toList &&
       compatOf L u₁ u₂ K₁ K₂ (pruned L u₁ u₂ K₁ K₂ true key) P)

theorem compatB_sound {KC : Array UnitKeys} {L : Linked} {u₁ u₂ : Nat} {init : List (Nat × Nat)}
    {P : (Nat → Nat → Bool) → Bool} (h : compatB KC L u₁ u₂ init P = true) : L.CompatBy u₁ u₂ P := by
  simp only [compatB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact compatOf_sound rfl rfl h
  · exact compatOf_sound rfl rfl h

/-- `C.Linked.CompatTy`, decided (soundly). -/
def compatTyB (KC : Array UnitKeys) (L : Linked) (u₁ u₂ : Nat) (t₁ t₂ : CType) : Bool :=
  compatB KC L u₁ u₂ (tyPairs t₁ t₂) (tyCompatIn · (L.enumRel u₁ u₂) t₁ t₂)

theorem compatTyB_sound {KC : Array UnitKeys} {L : Linked} {u₁ u₂ : Nat} {t₁ t₂ : CType}
    (h : compatTyB KC L u₁ u₂ t₁ t₂ = true) :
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
  | .float80 _ | .float128 _ | .labelAddr .. => none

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
  match objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty with
  | some n => match d.2.init with
    | some i => (i.flat.toList.mapM (itemLen L d.1)).map List.sum == some n
    | none => true
  | none => true

theorem initOKB_sound {L : Linked} {d : Nat × GlobalVar} (h : initOKB L d = true) :
    ∀ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n → ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n := by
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

/-- The composite at the end of an array chain of `t` (not through a
pointer, and not an atomic one, whose members `C.VolPart` and
`volRanges` do not look at). -/
def volHeldComp : QualType → Option Nat
  | .mk (.array e _) _ _ => volHeldComp e
  | .mk (.composite c) _ _ => some c
  | _ => none

/-- The composites still to look at (`todo`) have a member with a
volatile part (`C.hasVolatile` of its type, or a composite it holds,
at any depth): a walk of the table `cs` with the composites seen
(`seen`), each looked at once and skipped after (`dropWhile`), so its
cost is the members of the composites it reaches. The fuel counts the
composites looked at; out of it, the walk answers `true` (the caller
then refuses). -/
def volMembersB (cs : Array Composite) : Nat → List Nat → Std.HashSet Nat → Bool
  | 0, _, _ => true
  | fuel + 1, todo, seen =>
    match todo.dropWhile seen.contains with
    | [] => false
    | c :: todo =>
      match cs[c]? with
      | none => volMembersB cs fuel todo (seen.insert c)
      | some k =>
        k.members.any (fun m => hasVolatile m.type) ||
          volMembersB cs fuel (k.members.toList.filterMap (volHeldComp ·.type) ++ todo) (seen.insert c)

/-- An object of type `t`, with the table `cs`, has a volatile part at
any depth (`C.VolPart`), or the walk ran out of fuel: decided at the
cost of the array layers of the types it inspects and the members of
the composites it holds, with no volatile ranges computed (the
object's element count does not drive it). The fuel covers
every entry of the table once. -/
def volPartB (cs : Array Composite) (t : QualType) : Bool :=
  hasVolatile t ||
    match volHeldComp t with
    | none => false
    | some c => volMembersB cs (cs.size + 1) [c] {}

/-- The common definitions of `s`, each with its unit's composite
table (looked up once). -/
def commonDecls (L : Linked) (s : Sym) : List ((Nat × GlobalVar) × Array Composite) :=
  ((L.objDecls s).filter (·.2.common)).map fun d => (d, L.comps d.1)

/-- Four of `commonsOKB`'s checks, grouped for its diagnostic
(`coreProblemWith`): every common definition is tentative, has no
initialiser and has a size, and all have the first one's alignment (not
the size comparison, the symbol names, the alternate names or the
volatile bytes). -/
def commonsBaseB (L : Linked) (s : Sym) : Bool :=
  let cs := commonDecls L s
  cs.all (fun (d, u) => decide (d.2.status = .tentative) && d.2.init.isNone &&
      (objSize L.target u (L.enums d.1) d.2.type.ty).isSome) &&
    match cs with
    | [] => true
    | (d0, _) :: rest => rest.all fun (d, _) => decide (d.2.align = d0.2.align)

/-- Two common definitions of `s` have different known sizes (for the
diagnostic: `sameSize`, in `symOKPre`, refuses them first). -/
def commonSizesDifferB (L : Linked) (s : Sym) : Bool :=
  match (commonDecls L s).filterMap (fun (d, u) => objSize L.target u (L.enums d.1) d.2.type.ty) with
  | [] => false
  | n :: rest => rest.any (· != n)

/-- Some common definition of `s` has a volatile part (`volPartB`). -/
def commonsVolB (L : Linked) (s : Sym) : Bool :=
  (commonDecls L s).any fun (d, u) => volPartB u d.2.type

/-- No weak alternate name of `d`'s symbol in its unit (`sharedGlobals`). -/
def sharedWeakFreeB (L : Linked) (d : Nat × GlobalVar) : Bool :=
  match L.units[d.1]? with
  | some P => P.sharedGlobals.toList.all fun g => g.symbol != d.2.symbol || !g.attrs.weak
  | none => true

theorem sharedWeakFreeB_sound {L : Linked} {d : Nat × GlobalVar} (h : sharedWeakFreeB L d = true) :
    ∀ P ∈ L.units[d.1]?, ∀ g ∈ P.sharedGlobals.toList, g.symbol = d.2.symbol → g.attrs.weak = false := by
  intro P hP g hg hs
  unfold sharedWeakFreeB at h
  rw [Option.mem_def.1 hP] at h
  have := List.all_eq_true.1 h g hg
  simpa [hs] using this

/-- `C.Linked.WF.commons` on the symbol `s`, checked soundly (a sufficient condition): each common
definition is compared with the first (`commonDecls`), whose size and
volatile ranges are computed once, which gives the pairs. A lone common
definition computes no volatile ranges. Others are compared only when
none has a volatile part (`volPartB`), their ranges then being empty;
with one, the link is refused, a limit of this check
(docs/COMPLETENESS.md, #979). -/
def commonsOKB (L : Linked) (s : Sym) : Bool :=
  let cs := commonDecls L s
  cs.all (fun (d, _) => decide (d.2.status = .tentative) && d.2.init.isNone &&
    !ldAssigned.contains d.2.symbol && sharedWeakFreeB L d) &&
  match cs with
  | [] => true
  | (d0, u0) :: rest =>
    match objSize L.target u0 (L.enums d0.1) d0.2.type.ty with
    | none => false
    | some n =>
      rest.isEmpty || (!volPartB u0 d0.2.type &&
        let r := volRanges L.target u0 (L.enums d0.1) n d0.2.type
        rest.all fun (d, u) => decide (objSize L.target u (L.enums d.1) d.2.type.ty = some n) &&
          decide (d.2.align = d0.2.align) && !volPartB u d.2.type &&
          decide (volRanges L.target u (L.enums d.1) n d.2.type = r))

theorem mem_commonDecls {L : Linked} {s : Sym} {d : Nat × GlobalVar} (hd : d ∈ L.objDecls s)
    (hc : d.2.common = true) : (d, L.comps d.1) ∈ commonDecls L s :=
  List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, hc⟩, rfl⟩

theorem comps_of_mem_commonDecls {L : Linked} {s : Sym} {p : (Nat × GlobalVar) × Array Composite}
    (hp : p ∈ commonDecls L s) : p.2 = L.comps p.1.1 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  rfl

theorem commonsOKB_sound {L : Linked} {s : Sym} (h : commonsOKB L s = true) :
    ∀ d ∈ L.objDecls s, d.2.common = true →
      d.2.status = .tentative ∧ d.2.init = none ∧ ldAssigned.contains d.2.symbol = false ∧
        (∀ P ∈ L.units[d.1]?, ∀ g ∈ P.sharedGlobals.toList, g.symbol = d.2.symbol → g.attrs.weak = false) ∧
        ∃ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n ∧
        ∀ d' ∈ L.objDecls s, d'.2.common = true → d'.2.align = d.2.align ∧
          volRanges L.target (L.comps d'.1) (L.enums d'.1) n d'.2.type = volRanges L.target (L.comps d.1) (L.enums d.1) n d.2.type := by
  intro d hd hc
  unfold commonsOKB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  have hm := mem_commonDecls hd hc
  have hsd := h0 _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hsd
  refine ⟨hsd.1.1.1, hsd.1.1.2, hsd.1.2, sharedWeakFreeB_sound hsd.2, ?_⟩
  have hu : ∀ p ∈ commonDecls L s, p.2 = L.comps p.1.1 := fun p hp => comps_of_mem_commonDecls hp
  have hall : ∀ d' ∈ L.objDecls s, d'.2.common = true → (d', L.comps d'.1) ∈ commonDecls L s :=
    fun d' hd' hc' => mem_commonDecls hd' hc'
  revert hm hu hall h1
  generalize commonDecls L s = cs
  intro h1 hm hu hall
  cases cs with
  | nil => cases hm
  | cons p rest =>
    obtain ⟨d0, u0⟩ := p
    have hu0 : u0 = L.comps d0.1 := hu _ (List.mem_cons_self ..)
    subst hu0
    simp only at h1
    split at h1
    · cases h1
    · rename_i n hn
      refine ⟨n, ?_, ?_⟩
      · rcases List.mem_cons.1 hm with he | he
        · cases he; exact hn
        · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            List.all_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1 | h1
          · rw [List.isEmpty_iff] at h1; subst h1; cases he
          · exact (h1.2 _ he).1.1.1
      · intro d' hd' hc'
        have hm' := hall d' hd' hc'
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          List.all_eq_true, decide_eq_true_eq] at h1
        rcases h1 with h1 | h1
        · rw [List.isEmpty_iff] at h1; subst h1
          rw [List.mem_singleton] at hm hm'
          cases hm; cases hm'; exact ⟨rfl, rfl⟩
        · have key : ∀ q ∈ (d0, L.comps d0.1) :: rest, q.1.2.align = d0.2.align ∧
              volRanges L.target q.2 (L.enums q.1.1) n q.1.2.type = volRanges L.target (L.comps d0.1) (L.enums d0.1) n d0.2.type := by
            intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨rfl, rfl⟩
            · have := h1.2 q hq
              exact ⟨this.1.1.2, this.2⟩
          have k1 := key _ hm
          have k2 := key _ hm'
          exact ⟨k2.1.trans k1.1.symm, k2.2.trans k1.2.symm⟩

/-- The conditions of `C.Linked.WF` on one symbol, checked (soundly),
and the compiler slice's refusal of thread-local objects unless
`allowTls` (`symOK` refuses them; `coreProblem` asks whether that
refusal is the only reason a symbol fails), but for `Linked.WF.commons`
(`commonsOKB`, checked last, and by `coreProblemWith` only when these
pass). With `allowTls` it is a diagnostic predicate: it skips
`Linked.WF.tlsAgree` too, which `symOK` (`allowTls` false) implies. -/
def symOKPre (allowTls : Bool) (KC : Array UnitKeys) (L : Linked) (s : Sym) : Bool :=
  decide ((L.objDefs s).length + (L.funDefs s).length ≤ 1) &&
  ((L.objDecls s).isEmpty || (L.funDecls s).isEmpty) &&
  (L.objDecls s).all (fun d => (L.objDecls s).all fun d' =>
    decide (d.2.type.quals.cvr = d'.2.type.quals.cvr) && compatTyB KC L d.1 d'.1 d.2.type.ty d'.2.type.ty) &&
  (L.funDecls s).all (fun d => (L.funDecls s).all fun d' =>
    compatTyB KC L d.1 d'.1 (.function d.2.type) (.function d'.2.type)) &&
  (L.funDefs s).all (fun d => !(d.2.2.knr || !d.2.1.type.prototyped) ||
    (L.funDecls s).all fun d' => !d'.2.type.prototyped ||
      (!d'.2.type.variadic &&
        compatB KC L d'.1 d.1 (paramsPairs d'.2.type.params (d.2.2.params.toList.map (·.incoming)))
          (paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming))) &&
        d.2.2.params.all (fun p => !(p.incoming.ty.isAtomic && promoChanges p.incoming.ty)))) &&
  (s.unit.isNone || (L.objDefs s).length + (L.funDefs s).length == 1) &&
  (L.objDecls s).all (fun d => !declUsedB L d || declTypeOKB L.target (L.comps d.1) (L.enums d.1) d.2.type.ty) &&
  (L.objDefs s).all (fun d => (objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).isSome) &&
  (L.objDecls s).all (fun d => (L.objDecls s).all fun d' =>
    match objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty, objSize L.target (L.comps d'.1) (L.enums d'.1) d'.2.type.ty with
    | some n, some n' => n == n'
    | _, _ => true) &&
  (allowTls || (L.objDecls s).all (fun d => !d.2.threadLocal)) &&
  (L.objDecls s).all (fun d => d.2.attrs.visOnly) &&
  (L.funDecls s).all (fun d => d.2.attrs.visOnly) &&
  (L.funDecls s).all (fun d => decide (d.2.definition ≠ .inlineOnly)) &&
  (L.objDefs s).all (fun d => (L.objDecls s).all fun d' => decide (d'.2.align ∣ d.2.align)) &&
  (L.objDefs s).all (initOKB L)

/-- The conditions of `C.Linked.WF` on one symbol, checked (soundly),
and the compiler slice's refusal of thread-local objects unless
`allowTls` (`symOK` refuses them; `coreProblem` asks whether that
refusal is the only reason a symbol fails). With `allowTls` it is a
diagnostic predicate that skips `Linked.WF.tlsAgree` (as `symOKPre`). -/
def symOKWith (allowTls : Bool) (KC : Array UnitKeys) (L : Linked) (s : Sym) : Bool :=
  symOKPre allowTls KC L s && commonsOKB L s

/-- The conditions of `C.Linked.WF` on one symbol, and the slice's
refusal of thread-local objects, checked (soundly). -/
def symOK (KC : Array UnitKeys) (L : Linked) (s : Sym) : Bool := symOKWith false KC L s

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

/-- Each unit's references (`usedSyms`), as a set: `Linked.unitUses`
(`unitUsesIn_useSets`). Lazily: a unit's set is computed the first time
`visDefB` queries the references of a hidden declaration of it (defined
or not: the definitions are looked up after), and then once; a link
with no hidden declaration walks no body. -/
def useSets (L : Linked) : Array (Thunk (Std.HashSet String)) :=
  L.units.toArray.map fun P => Thunk.mk fun _ => Std.HashSet.ofList (usedSyms P)

/-- `Linked.unitUses`, read from `useSets`. -/
def unitUsesIn (U : Array (Thunk (Std.HashSet String))) (u : Nat) (n : String) : Bool :=
  match U[u]? with
  | some h => h.get.contains n
  | none => false

theorem unitUsesIn_useSets (L : Linked) (u : Nat) (n : String) :
    unitUsesIn (useSets L) u n = L.unitUses u n := by
  unfold unitUsesIn useSets Linked.unitUses
  rw [Array.getElem?_map, List.getElem?_toArray]
  cases L.units[u]? <;> simp [Thunk.get]

/-- `C.Linked.WF.visDef` of one symbol, decided (with `U`, the units'
references, `useSets`): an external symbol that a unit declares hidden
and refers to is defined by a unit. The cheap tests first: a symbol
with no hidden declaration passes on its declarations' attributes
alone (a default-only link looks up no definition and no reference); a
unit's references are read only for a hidden declaration of it, from
sets computed at most once per unit, and only for units such a
declaration names; the definitions last. -/
def visDefB (L : Linked) (U : Array (Thunk (Std.HashSet String))) (s : Sym) : Bool :=
  s.unit.isSome ||
    !((L.objDecls s).any (fun d => d.2.attrs.visibility == some .hidden && unitUsesIn U d.1 s.name) ||
      (L.funDecls s).any (fun d => d.2.attrs.visibility == some .hidden && unitUsesIn U d.1 s.name)) ||
    !(L.objDefs s).isEmpty || !(L.funDefs s).isEmpty

theorem visDefB_sound {L : Linked} {s : Sym} (h : visDefB L (useSets L) s = true) : s.unit = none →
    ((L.objDecls s).any (fun d => d.2.attrs.visibility == some .hidden && L.unitUses d.1 s.name) ||
      (L.funDecls s).any (fun d => d.2.attrs.visibility == some .hidden && L.unitUses d.1 s.name)) = true →
    (L.objDefs s ≠ [] ∨ L.funDefs s ≠ []) := by
  intro hu hh
  simp only [visDefB, unitUsesIn_useSets] at h
  simp only [hu, Option.isSome_none, hh, Bool.not_true, Bool.false_or, Bool.or_false,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact h

/-- `C.Linked.WF.flexLevel`, decided: every unit's trailing-array level
(`Profile.flexArrays`) is unit 0's. -/
def flexLevelB (L : Linked) : Bool :=
  (List.range L.units.length).all fun u => (L.profile u).flexArrays == (L.profile 0).flexArrays

theorem flexLevelB_sound {L : Linked} (h : flexLevelB L = true) :
    ∀ u < L.units.length, ∀ u' < L.units.length, (L.profile u).flexArrays = (L.profile u').flexArrays := by
  simp only [flexLevelB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro u hu u' hu'
  rw [h u hu, h u' hu']

/-- **`C.Linked.WF`, checked**: soundly (`wfCore_sound`), not completely,
as a union's correspondence is found greedily (`membersCorrB`).
`wfCheck` is the link check, which also
refuses, as the intake does, enumerated members outside the slice
(`Slice.memberEnumOk`), complex and atomic members of structures and
unions a linked symbol's declarations reach. It is
stricter than `C.Linked.WF` on thread-local objects, which it refuses
(`symOK`) where `C.Linked.WF` only asks the declarations to agree
(`tlsAgree`, `tlsNoAddr`, `tlsNoRef`): the compiler's slice has no
thread-local storage yet (`slice.global`), so the link check refuses
what the semantics alone admits. -/
def wfCoreWith (U : Array (Thunk (Std.HashSet String))) (L : Linked) : Bool :=
  let KC := keyCache L
  L.units.all (fun P => decide (P.target = L.target.name)) && L.syms.all (symOK KC L) &&
    L.units.all noTlsRef && L.syms.all (visDefB L U) && L.noreturnNamesOK && flexLevelB L

/-- `wfCoreWith` with the units' reference sets (`useSets`); `problem`
shares them with its diagnosis (`coreProblemWith`). -/
def wfCore (L : Linked) : Bool := wfCoreWith (useSets L) L

theorem symOK_sound {KC : Array UnitKeys} {L : Linked} {s : Sym} (h : symOK KC L s = true) :
    (L.objDefs s).length + (L.funDefs s).length ≤ 1 ∧
    (L.objDecls s = [] ∨ L.funDecls s = []) ∧
    (∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s,
      d.2.type.quals.cvr = d'.2.type.quals.cvr ∧ L.CompatTy d.1 d'.1 d.2.type.ty d'.2.type.ty) ∧
    (∀ d ∈ L.funDecls s, ∀ d' ∈ L.funDecls s, L.CompatTy d.1 d'.1 (.function d.2.type) (.function d'.2.type)) ∧
    (∀ d ∈ L.funDefs s, (d.2.2.knr = true ∨ d.2.1.type.prototyped = false) → ∀ d' ∈ L.funDecls s,
      d'.2.type.prototyped = true →
        d'.2.type.variadic = false ∧
          L.CompatBy d'.1 d.1 (paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming))) ∧
          d.2.2.params.all (fun p => !(p.incoming.ty.isAtomic && promoChanges p.incoming.ty)) = true) ∧
    (s.unit.isSome → (L.objDefs s).length + (L.funDefs s).length = 1) ∧
    (∀ d ∈ L.objDecls s, L.DeclUsed d → DeclTypeOK L.target (L.comps d.1) (L.enums d.1) d.2.type.ty) ∧
    (∀ d ∈ L.objDefs s, (objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).isSome) ∧
    (∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s, ∀ n n',
      objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n →
      objSize L.target (L.comps d'.1) (L.enums d'.1) d'.2.type.ty = some n' → n = n') ∧
    (∀ d ∈ L.objDecls s, d.2.threadLocal = false) ∧
    (∀ d ∈ L.objDecls s, d.2.attrs.visOnly = true) ∧
    (∀ d ∈ L.funDecls s, d.2.attrs.visOnly = true) ∧
    (∀ d ∈ L.funDecls s, d.2.definition ≠ .inlineOnly) ∧
    (∀ d ∈ L.objDefs s, ∀ d' ∈ L.objDecls s, d'.2.align ∣ d.2.align) ∧
    (∀ d ∈ L.objDefs s, ∀ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n →
      ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n) ∧
    (∀ d ∈ L.objDecls s, d.2.common = true →
      d.2.status = .tentative ∧ d.2.init = none ∧ ldAssigned.contains d.2.symbol = false ∧
        (∀ P ∈ L.units[d.1]?, ∀ g ∈ P.sharedGlobals.toList, g.symbol = d.2.symbol → g.attrs.weak = false) ∧
        ∃ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n ∧
        ∀ d' ∈ L.objDecls s, d'.2.common = true → d'.2.align = d.2.align ∧
          volRanges L.target (L.comps d'.1) (L.enums d'.1) n d'.2.type = volRanges L.target (L.comps d.1) (L.enums d.1) n d.2.type) := by
  simp only [symOK, symOKWith, symOKPre, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hz⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨h1, ?_, fun d hd d' hd' => ?_, fun d hd d' hd' => compatTyB_sound (h4 d hd d' hd'), ?_, ?_,
    fun d hd hu => declTypeOKB_sound (by simpa [declUsedB_complete hu] using h7 d hd), h8, ?_, fun d hd => by simpa using h9 d hd, h10, h11, h12, h13,
    fun d hd => initOKB_sound (h14 d hd), fun d hd hc => ?_⟩
  · simpa [Bool.or_eq_true, List.isEmpty_iff] using h2
  · exact ⟨(h3 d hd d' hd').1, compatTyB_sound (h3 d hd d' hd').2⟩
  · intro d hd hk d' hd' hp
    have h := h5 d hd
    have hk' : (d.2.2.knr || !d.2.1.type.prototyped) = true := by
      rcases hk with hk | hk <;> simp [hk]
    simp only [hk', Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have := h d' hd'
    simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1, compatB_sound this.1.2, this.2⟩
  · intro hu
    rcases (by simpa [Bool.or_eq_true] using h6 : s.unit = none ∨ _) with hn | hn
    · simp [hn] at hu
    · exact hn
  · intro d hd d' hd' n n' hn hn'
    have := hz d hd d' hd'
    rw [hn, hn'] at this
    simpa using this
  · exact commonsOKB_sound h15 d hd hc

/-- **Soundness**: a set of units `wfCore` accepts links (`C.Linked.WF`). -/
theorem wfCore_sound {L : Linked} (h : wfCore L = true) : L.WF := by
  simp only [wfCore, wfCoreWith, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ht, hs⟩, hn⟩, hv⟩, hnr⟩, hfx⟩ := h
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
    fun s m => visDefB_sound (hv s m),
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun s m => (k s m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hnr,
    flexLevelB_sound hfx⟩

/-- No declaration of the symbol `s`, used or not, names a structure or
union that has, or reaches through its members, a member of an
enumerated type outside the slice (`Slice.memberEnumOk`, with the
declaring unit's table), or of a complex or atomic type (`Slice.linkFree`): a restriction of
the slice, which `C.Linked.WF` (comparing these types as C17 6.2.7p1
does) does not need. The intake refuses this of the symbols a unit
defines or uses (`Slice.checkLinkReach`); this refuses it of the unused
declarations of a symbol another unit contributes. -/
def enumOK (L : Linked) (s : Sym) : Bool :=
  (L.objDecls s).all (fun d => VerifiedCC.Frontend.Slice.reachAll (L.comps d.1) (VerifiedCC.Frontend.Slice.linkFree (L.enums d.1))
      (VerifiedCC.Frontend.Slice.QualType.comps d.2.type)) &&
    (L.funDecls s).all fun d => VerifiedCC.Frontend.Slice.reachAll (L.comps d.1) (VerifiedCC.Frontend.Slice.linkFree (L.enums d.1))
      (VerifiedCC.Frontend.Slice.FunType.comps d.2.type)

/-- The walks of `enumUnitsOK`: one per unit (issue #91), of its table,
from the combined roots of every declaration in the unit of a symbol of
the linked program (`Linked.syms`), which are the declarations `enumOK`
checks (`Linked.objDecls`, `Linked.funDecls`: a unit's declaration of `s`
is one whose `symOf` is `s`). -/
def enumWalks (L : Linked) : List (Array Composite × Array EnumInfo × List Nat) :=
  let syms := L.syms
  L.units.zipIdx.map fun (P, u) =>
    (P.composites, P.enums,
      (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage ∈ syms)).flatMap
          (fun g => VerifiedCC.Frontend.Slice.QualType.comps g.type) ++
        (P.functions.toList.filter fun f => decide (symOf u f.symbol f.linkage ∈ syms)).flatMap
          (fun f => VerifiedCC.Frontend.Slice.FunType.comps f.type))

/-- One walk of `enumUnitsOK`: every structure or union reachable from
`roots` in the table `cs` has no member of an enumerated type outside the
slice (with the unit's enumeration table `es`), nor a complex or atomic
member (`Slice.linkFree`). -/
def enumWalk (cs : Array Composite) (es : Array EnumInfo) (roots : List Nat) : Bool :=
  VerifiedCC.Frontend.Slice.reachAll cs (VerifiedCC.Frontend.Slice.linkFree es) roots

/-- `enumUnitsOK` with its walk `walk` in a monad, so that a test can
count the walks the link check makes (issue #111): `enumUnitsOK` is it
with `enumWalk` in `Id` (DriverTests `enum_units_once`). -/
def enumUnitsOKBy {m : Type → Type} [Monad m] (walk : Array Composite → Array EnumInfo → List Nat → m Bool)
    (L : Linked) : m Bool :=
  (enumWalks L).allM fun (cs, es, roots) => walk cs es roots

/-- `enumOK` of every symbol of the linked program, with one walk of each
unit's table (`enumWalks`), not one per declaration: each `reachAll`
folds over its whole table, so walking per declaration cost symbols
times table entries (1,000 globals over 4,000 structures: 2.5 s against
0.2 s, measured). `enumOK`, one walk per declaration, names the symbol
at fault once this fails. -/
def enumUnitsOK (L : Linked) : Bool :=
  Id.run (enumUnitsOKBy (fun cs es roots => pure (enumWalk cs es roots)) L)

/-! ### Twins across units (fn-ptr F3b-ii, `slice.fnptr-twin`)

The intake refuses a function type naming an entry with a twin in its
own unit (`Slice.checkTwins`). Two units can hold the twins instead:
`struct S { int a; }` in one, `struct S { long b; }` in another, and a
foreign definition of `int f(struct S *)` with `struct S` incomplete,
compatible with both (C17 6.2.7p1). A pointer to `f` that one unit
converts to `int (*)(void)` and the other converts back and calls is
called as C17 defines it (6.3.2.3p8, 6.5.2.2p9), but neither unit is a
home whose tables make the definition's type compatible with both units'
(docs/C-SEMANTICS.md, the home of an external definition), so the
semantics leaves the call undefined. Untagged structures of the same
member data whose sizes differ (`struct { int n; char d[]; }`,
`struct { int n; char d[8]; }`), compatible in C17 and not under
`C.CompMatch`, are another such pair. Here an entry counts as twinned
also when another unit of the link has a twin of it (`Slice.compTwin`)
that `compatTyB` does not find compatible with it, and the intake's sites
(`Slice.twinHits`, with the unit's `used` recomputed by `Slice.defsCheck`)
are checked again with it: the refusal is the intake's at the same
sites, with the twinned set widened. Only the entries some site names
(`fnNamed`) are compared across units, and the used declarations are
recomputed only for a unit with such an entry. A link whose units' twins
are all found compatible is not checked further: the definition's home
can then be any unit naming one of them. -/

/-- The entries of a unit's table that a function type names at a site
of the twin refusal (`Slice.twinHits`), over the sites of every
declaration (`used` taken to hold of every symbol: a superset of the
intake's sites), found one at a time: each round's walk excludes the
entries found already, so it finds a new one or none. Every entry
named at a site is found within `size + 1` rounds (each round but the
last finds a new entry of the table); should a round find an index
outside the table, or the rounds run out, every entry of the table is
returned, so that no named entry is missed. Only these entries can
make a site refuse (`crossTwinHit`), so only they are compared with the
other units' (`crossTwins`). -/
def fnNamed (P : Program) : List Nat :=
  let n := P.composites.size
  let rec go : Nat → List Nat → List Nat
    | 0, _ => List.range n
    | k + 1, seen =>
      match (VerifiedCC.Frontend.Slice.twinHits (fun c => !seen.contains c) (fun _ => false) P (fun _ => true))[0]? with
      | none => seen
      | some h => if h.comp < n then go k (h.comp :: seen) else List.range n
  go (n + 1) []

/-- The pairs (an entry of unit `u₁` among `cs`, an entry of unit `u₂`)
that are twins (`Slice.compTwin`). -/
def crossTwinPairs (L : Linked) (u₁ u₂ : Nat) (cs : List Nat) : List (Nat × Nat) :=
  let cs₂ := (L.comps u₂).toList.zipIdx
  cs.flatMap fun i => match (L.comps u₁)[i]? with
    | some a => cs₂.filterMap fun (b, j) => if VerifiedCC.Frontend.Slice.compTwin a b then some (i, j) else none
    | none => []

/-- For each unit, its entries named at its sites (`fnNamed`) that have
a twin in another unit that `compatTyB` does not find compatible with
them, each with one such twin (the unit and the entry). The twins of
two units are first tried together (one `compatB`), and one by one only
if that fails. -/
def crossTwins (KC : Array UnitKeys) (L : Linked) : Array (List (Nat × Nat × Nat)) :=
  let n := L.units.length
  (Array.range n).map fun u =>
    let cs := fnNamed (L.prog u)
    if cs.isEmpty then [] else
    (List.range n).foldl (fun acc v =>
      if u == v then acc else
      let ps := crossTwinPairs L u v cs
      if ps.isEmpty || compatB KC L u v ps (fun R => ps.all fun (a, b) =>
          tyCompatIn R (L.enumRel u v) (.composite a) (.composite b)) then acc
      else acc ++ ps.filterMap fun (a, b) =>
        if compatTyB KC L u v (.composite a) (.composite b) then none else some (a, v, b)) []

/-- The first site of a unit (`Slice.twinHits`) whose type holds a
function type naming an entry twinned in its unit or across units
(`crossTwins`), with the unit, the entry's cross-unit twin if it has one,
and the site. -/
def crossTwinHit (L : Linked) : Option (Nat × Option (Nat × Nat) × VerifiedCC.Frontend.Slice.TwinHit) :=
  let X := crossTwins (keyCache L) L
  (List.range L.units.length).findSome? fun u =>
    let xs := X.getD u []
    if xs.isEmpty then none else
    let P := L.prog u
    let tw := VerifiedCC.Frontend.Slice.twinned P.composites
    let defs := VerifiedCC.Frontend.Slice.defsCheck true P
    let bad (c : Nat) : Bool := tw.getD c false || xs.any (·.1 == c)
    -- A retained declaration (a common definition the common rule made a
    -- declaration, `C.Linked.dropShadowedCommons`) is walked as a used
    -- one: the unit defined it, so its type is a site as it was before
    -- the rewrite.
    let ret := L.retained u
    (VerifiedCC.Frontend.Slice.twinHits bad (fun _ => false) P (fun n => defs.refs.contains n || ret.contains n))[0]?.map fun h =>
      (u, (xs.find? (·.1 == h.comp)).map (·.2), h)

/-- No unit of the link has a site whose type holds a function type
naming an entry with an incompatible twin in another unit
(`crossTwinHit`). -/
def twinUnitsOK (L : Linked) : Bool := (crossTwinHit L).isNone

/-- Why `twinUnitsOK` fails: the first site, with its entry and the
other unit's twin. -/
def twinProblem (L : Linked) : String :=
  match crossTwinHit L with
  | some (u, x, h) =>
    let twin := match x with
      | some (v, b) => s!"another C unit of the link has {VerifiedCC.Frontend.Slice.compDesc (L.comps v) b}"
      | none => "the unit has another entry"
    s!"{h.loc}: {h.what} has type '{VerifiedCC.Frontend.Slice.QualType.show (L.enums u) h.type}', whose function type names {VerifiedCC.Frontend.Slice.compDesc (L.comps u) h.comp}, and {twin}, of the same tag and kind or, untagged, of the same member names and bit-field widths, that the link check does not find compatible with it: a type of a third unit may be compatible with both (C17 6.2.7p1), and then a call through a pointer converted between function types naming the two may be defined in C17 where the semantics, which compares the called type with the function's through the defining unit's tables (or those of one home unit, for a definition outside the checked units) and asks completed entries of two units for one layout (C.CompMatch), leaves it undefined; refused as a conservative test for that possible mismatch (decision 72; docs/C-SEMANTICS.md, the home of an external definition) [slice.fnptr-twin]"
  | none => "the link check fails"

/-- **Enumerated twins across units** (decision 72, docs/design/ENUMS.md
E3-ii): the first pair of units `u < v` and entries of their tables that
are compatible in C17 (6.2.7p1: complete, the same tag, the same
constants) but of different compatible integer types or uses of a fixed
underlying type (`Slice.enumTwin`: GCC's `packed` attribute or
`-fshort-enums` in one unit), which the semantics' `C.enumMatch` does not
relate. A call through a pointer type naming one of a function defined
with the other, or a `va_arg` of a pointer to one of an argument of a
pointer to the other, is defined in C and undefined in the semantics.
Refused, every pair of the units' tables whether or not they are used;
the intake refuses twins within one unit (`Slice.checkEnumTwins`). -/
def enumTwinHit (L : Linked) : Option (Nat × Nat × EnumInfo) :=
  -- The units' nonempty tables once, in order, each with its index.
  let ts := ((List.range L.units.length).map fun u => (u, (L.enums u).toList)).filter (!·.2.isEmpty)
  let rec go : List (Nat × List EnumInfo) → Option (Nat × Nat × EnumInfo)
    | [] => none
    | (u, es) :: rest =>
      (rest.findSome? fun (v, es') =>
        es.findSome? fun e => if es'.any (VerifiedCC.Frontend.Slice.enumTwin e) then some (u, v, e) else none) <|> go rest
  go ts

/-- No two units of the link have enumerated twins (`enumTwinHit`). -/
def enumTwinUnitsOK (L : Linked) : Bool := (enumTwinHit L).isNone

/-- Why `enumTwinUnitsOK` fails. -/
def enumTwinProblem (L : Linked) : String :=
  match enumTwinHit L with
  | some (u, v, e) =>
    s!"C units {u + 1} and {v + 1} of the link have complete enumerated types{(e.tag.map (s!" 'enum " ++ · ++ "'")).getD " without a tag"} with the same constants and different compatible integer types (GCC's packed attribute or -fshort-enums): they are compatible in C17 (6.2.7p1), but the semantics compares enumerated types of two units by their compatible integer types too (C.enumMatch), so a call or va_arg through one of a function or argument of the other would be undefined there where C defines it; refused as a conservative test (decision 72, docs/design/ENUMS.md E3-ii) [slice.type]"
  | none => "the link check fails"

/-- **Calls out with an enumerated type in the signature** (decision 72,
docs/design/ENUMS.md E3-ii): the first unit and declaration among its
used declarations of a function it does not define whose type holds an
enumerated type, or, in a unit with an enumerated type, that has a
declaration at block scope (`Slice.enumOutDecls`, with the unit's `used` as
`crossTwinHit` recomputes it), when no unit of the link defines the
function, so that the environment does (`C.Linked.funDefs` empty;
`C.ExtDefOK`). The environment's definition is read in one home unit's
tables, which another translation unit's enumerated type may not be in:
with `int f(enum E *);` declared, for `enum E { V = 256 }`, and the
environment's `f` taking a pointer to GCC's `packed` `enum E { V = 256
}`, of compatible type `unsigned short`, a direct call and a call
through a pointer of type `int (*)(unsigned short *)` the environment
gives are both defined in C (C17 6.2.7p1, 6.7.2.2p4, 6.5.2.2p9), and no
type of a home is compatible with both. A function one of the link's
units defines is called by `C.CallStep.internal`, at its definition's
type, and is not refused. A declaration the unit does not use is not
refused (as before E3-ii, when the intake refused the used ones by
type): `C.ExtDefOK` still compares it, a known imprecision
(docs/C-SEMANTICS.md, the home of an external definition). -/
def enumOutHit (L : Linked) : Option (Nat × FunctionDecl) :=
  (List.range L.units.length).findSome? fun u =>
    let P := L.prog u
    let cands := VerifiedCC.Frontend.Slice.enumOutDecls P (fun _ => true)
    if cands.isEmpty then none else
    let defs := VerifiedCC.Frontend.Slice.defsCheck true P
    let ret := L.retained u
    (VerifiedCC.Frontend.Slice.enumOutDecls P (fun n => defs.refs.contains n || ret.contains n)).findSome? fun f =>
      if (L.funDefs (symOf u f.symbol f.linkage)).isEmpty then some (u, f) else none

/-- No unit calls out to the environment through a declaration whose
type holds an enumerated type (`enumOutHit`). -/
def enumOutOK (L : Linked) : Bool := (enumOutHit L).isNone

/-- Why `enumOutOK` fails. -/
def enumOutProblem (L : Linked) : String :=
  match enumOutHit L with
  | some (u, f) =>
    s!"{f.loc}: the function '{f.name}', of type '{VerifiedCC.Frontend.Slice.QualType.show (L.enums u) (.mk (.function f.type) {} none)}', which holds an enumerated type or, in a unit with one, is declared at block scope (where its visible type may hold one), is declared and used but defined by no C unit of the link: the environment's definition is read in one unit's tables, and another translation unit's enumerated type (GCC's packed attribute, -fshort-enums, a forward declaration) may be compatible with types the semantics does not relate (C17 6.2.7p1, 6.7.2.2p4), so its calls may be defined in C17 where the semantics leaves them undefined; refused as a conservative test until the environment's definition has tables of its own (decision 72; docs/design/ENUMS.md E3-ii; docs/C-SEMANTICS.md, the home of an external definition) [slice.type]"
  | none => "the link check fails"

/-- `wfCheck` given `wfCore`'s result: the one place that combines it
with the member-type guard (`enumUnitsOK`), the twin guard
(`twinUnitsOK`), the enumerated twin guard (`enumTwinUnitsOK`) and the
enumerated call-out guard (`enumOutOK`), so that `problem`, which has computed
`wfCore` already, runs neither test twice (issue #111). -/
def wfCheckWith (core : Bool) (L : Linked) : Bool :=
  core && enumUnitsOK L && twinUnitsOK L && enumTwinUnitsOK L && enumOutOK L

/-- **The link check** of units elaborated by the frontend, for any
caller (the driver's post-link gate through `problem`, `--check-image`
of C units, and the tests): `C.Linked.WF` (`wfCore`), and the slice's
restriction that no declaration of a linked symbol reaches a member of
an enumerated type outside the slice, or a complex or atomic member
(`enumUnitsOK`, `enumOK`), as the intake refuses of the symbols a unit
defines or uses; and that no function type names composites of two
units that the link check does not find compatible (`twinUnitsOK`,
`slice.fnptr-twin`).

Enumerated types elsewhere in a declaration's type are compared by
their definitions (C17 6.2.7p1), and this does not refuse them (issue
#111): a prototype returning `enum e { A }` does not link with a
definition returning `enum d { B, C }`, whatever their indices, and
does with one returning `enum e { A }`. Since docs/design/ENUMS.md
E3-ii the intake admits enumerated parameters and results; the
semantics' calls compare them at the units' tables (`C.Linked.CompatTy`).
A caller with elaborated units that have not passed the intake
(`Slice.check`) gets `C.Linked.WF` from this check, not the slice.

Not checked (issue #91): that the alignment specifiers of an object's
declarations agree, as C17 6.7.5p8 (C11 6.7.5p7) asks of `_Alignas`:
where the definition has a specifier, each other declaration has none
or one that specifies equivalent alignment, and where the definition
has none, so does each other declaration (a plain `int g = 1;` beside
another unit's declaration of `g` with `_Alignas(4)` violates it,
though the effective alignments agree). The pinned frontend records, for each declaration, the effective
nonzero alignment of its `_Alignas` specifiers (`DeclLoc.alignas`;
`_Alignas(0)` alone gives none) apart from that of GNU's `aligned`
(`DeclLoc.gnuAligned`, a
minimum, which GCC links with a larger one on the definition:
`aligned(4)` declared against `aligned(16)` defined), but this check
reads only the effective alignment per object, merged over its
declarations, and compares no specifiers. It requires each
declaration's alignment to divide the definition's (`C.Linked.WF`),
which is what the program needs, so a link it accepts can still have
declarations whose `_Alignas` specifiers C17 forbids. -/
def wfCheck (L : Linked) : Bool :=
  wfCheckWith (wfCore L) L

/-- **Soundness**: a set of units `wfCheck` accepts links (`C.Linked.WF`). -/
theorem wfCheck_sound {L : Linked} (h : wfCheck L = true) : L.WF := by
  -- Through `wfCore` alone, so that the guards after it may change.
  cases hc : wfCore L
  · simp [wfCheck, wfCheckWith, hc] at h
  · exact wfCore_sound hc

/-- Why units that pass `wfCore` fail `enumUnitsOK`: the first symbol a
declaration of which reaches a member whose type mentions an enumerated
type outside the slice, or a complex or atomic type
(`enumOK`), which the slice refuses, though the units link. -/
def enumProblem (L : Linked) : String :=
  match L.syms.find? (!enumOK L ·) with
  | some s => s!"a declaration of '{s.name}' names a structure or union that has, or reaches through its members, a member whose type mentions an enumerated type outside the slice (a one-byte, bit-precise, 128-bit or incomplete one, a GNU one with a constant outside int and no fixed underlying type, a bit-field, or one in a function type), or a complex or atomic type; these types in structures and unions are outside the slice"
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

/-- The first external function declaration of `L` (an entry or another
C name of its symbol, `functions` or `sharedFunctions`) declared
`_Noreturn` whose symbol another such declaration has under another C
name: the symbol and the two names (`Linked.noreturnNamesOK` fails
exactly when there is one). -/
def noreturnNamePair (L : Linked) : Option (String × String × String) :=
  let ext := L.units.flatMap fun P =>
    (P.functions.toList ++ P.sharedFunctions.toList).filter (·.linkage == .external)
  ext.findSome? fun f =>
    if f.noreturn then (ext.find? fun g => g.symbol == f.symbol && g.name != f.name).map
      fun g => (f.symbol, f.name, g.name) else none

/-- Why units fail `wfCore`: a target, the first symbol whose
declarations do not agree (`symOK`), the first symbol declared hidden,
by a declaration whose own unit refers to it, that no unit defines
(`visDefB`), a symbol declared `_Noreturn` with two C names
(`Linked.noreturnNamesOK`, naming the symbol and both names when
`noreturnNamePair` finds them), units at different trailing-array
levels (`flexLevelB`, naming, by `name`, the first unit and the first
whose level is not the first unit's), or the first static initialiser
naming a thread-local object (`noTlsRef`, `tlsRefOf`). A thread-local
object that only the compiler's slice refuses is reported after any
initialiser that names it, which no compiler support would admit
(`tlsInitProblem`). -/
def coreProblemWith (U : Array (Thunk (Std.HashSet String))) (L : Linked)
    (name : Nat → String := fun u => s!"unit {u + 1}") : Option String :=
  if !L.units.all (fun P => decide (P.target = L.target.name)) then
    some s!"a unit was not elaborated for {L.target.name}"
  else
    let KC := keyCache L
    match L.syms.find? (!symOK KC L ·) with
    | some s => some <|
      -- Thread-local storage: when the declarations agree that it is
      -- thread-local (`tlsAgree`) and the slice's refusal is the only
      -- check the symbol fails, say so; when they agree in all else but
      -- not on thread storage duration, cite that rule.
      if symOKWith true KC L s then
        if (L.objDecls s).all (·.2.threadLocal) then
          (tlsInitProblem L).getD
            s!"'{s.name}' is a thread-local object (_Thread_local, __thread), which the compiler does not support yet"
        else s!"the declarations of '{s.name}' do not agree on _Thread_local (C11 6.7.1p3: C.Linked.WF.tlsAgree)"
      else if symOKPre true KC L s && !commonsOKB L s then
        if !((L.objDecls s).all (·.2.threadLocal) || (L.objDecls s).all (!·.2.threadLocal)) then
          s!"the declarations of '{s.name}' do not agree on _Thread_local (C11 6.7.1p3: C.Linked.WF.tlsAgree)"
        else if (commonDecls L s).any (fun (d, _) => ldAssigned.contains d.2.symbol) then
          s!"the common symbol '{s.name}' is a name the model reserves because GNU ld can assign it or make it itself (C.ldAssigned: _edata, _end, _DYNAMIC, __GNU_EH_FRAME_HDR, ...), when it would not be the units' object (a model restriction: C.Linked.WF.commons)"
        else if (commonDecls L s).any (fun (d, _) => !sharedWeakFreeB L d) then
          s!"the common symbol '{s.name}' has a weak alternate name in its unit, with which GCC may emit both .comm and .weak, which GNU as refuses (a model restriction: C.Linked.WF.commons)"
        else if (commonDecls L s).any (fun (d, _) => decide (d.2.status ≠ .tentative)) then
          s!"a common entry of '{s.name}' is not a tentative definition (C17 6.9.2p2; C.Linked.WF.commons)"
        else if !commonsBaseB L s then
          s!"the common definitions of '{s.name}' differ in alignment, or one has an initialiser or no size: the C semantics merges common symbols (C17 J.5.11) only when they agree (a model restriction: C.Linked.WF.commons)"
        else if commonsVolB L s then
          s!"the common definitions of '{s.name}' have a volatile part, whose volatile bytes the link check does not compare (a limit of this check, #979: C.Linked.WF.commons)"
        else
          s!"the common definitions of '{s.name}' do not meet C.Linked.WF.commons (sizes or volatile bytes differ)"
      -- A common entry that is not tentative may fail `oneDef` (in
      -- `symOKPre`) beside another definition: name the status.
      else if (commonDecls L s).any (fun (d, _) => decide (d.2.status ≠ .tentative)) then
        s!"a common entry of '{s.name}' is not a tentative definition (C17 6.9.2p2; C.Linked.WF.commons)"
      else if commonSizesDifferB L s then
        s!"the common definitions of '{s.name}' differ in size (C.Linked.WF.sameSize, C.Linked.WF.commons)"
      -- Different common alignments fail `alignDef` (in `symOKPre`) when
      -- the smaller one is first: say so in either order.
      else if !commonsBaseB L s then
        s!"the common definitions of '{s.name}' differ in alignment, or one has an initialiser or no size: the C semantics merges common symbols (C17 J.5.11) only when they agree (a model restriction: C.Linked.WF.commons)"
      -- A used declaration whose type the semantics gives no size, such
      -- as an array of unknown size (`C.DeclTypeOK`, #1107): not a
      -- disagreement between declarations.
      else if (L.objDecls s).any (fun d => declUsedB L d && !declTypeOKB L.target (L.comps d.1) (L.enums d.1) d.2.type.ty) then
        s!"a used declaration of '{s.name}' has a type the C semantics gives no size, such as an array of unknown size (a model restriction, #1107: C.DeclTypeOK, C.Linked.WF.objTypes)"
      else s!"the declarations of '{s.name}' do not agree (C11 6.9p5, 6.2.7p2: C.Linked.WF)"
    | none =>
      match L.syms.find? (!visDefB L U ·) with
      | some s => some s!"'{s.name}' is declared with hidden visibility and referred to, but no C unit compiled here defines it: a hidden reference binds only to a definition in the static link, and a checked C unit must supply it, as the C semantics does not distinguish which object or library an external definition from the environment comes from (C.Linked.WF.visDef)"
      | none =>
        if !L.noreturnNamesOK then
          some <| match noreturnNamePair L with
          | some (sym, f, g) => s!"the symbol '{sym}' has two C names in the linked units, '{f}', declared _Noreturn (or noreturn), and '{g}' (at least one of them names the symbol by __asm__ or an alias), outside the semantics: the promise is the identifier's, C17 6.2.2p2 (C.Linked.WF.noreturnNames)"
          | none => "a function declared _Noreturn (or noreturn) has two C names for its symbol in the linked units (__asm__), outside the semantics: the promise is the identifier's, C17 6.2.2p2 (C.Linked.WF.noreturnNames)"
        else if !flexLevelB L then
          some <| match (List.range L.units.length).find? (fun u => (L.profile u).flexArrays != (L.profile 0).flexArrays) with
          | some u => s!"the units are compiled at different trailing-array levels (-fstrict-flex-arrays): {name 0} at level {(L.profile 0).flexArrays.val} and {name u} at level {(L.profile u).flexArrays.val}; a link of units at different levels is refused, a completeness limit (C.Linked.WF.flexLevel)"
          | none => "the units are compiled at different trailing-array levels (-fstrict-flex-arrays), which a link refuses (C.Linked.WF.flexLevel)"
        else some <| (tlsInitProblem L).getD "C.Linked.WF fails"

/-- `coreProblemWith` with fresh reference sets. -/
def coreProblem (L : Linked) : Option String := coreProblemWith (useSets L) L

/-- **The units `units` linked as the totality statement reads them**,
each a program with its profile: `Main.srcJ`'s linked source for x86-64
Linux (a unit index past the list has `Profile.base`; the profiles in an
array, so that a unit's is found without a walk of the list): the units,
with each common definition of a name some unit defines by an external
object definition that is not common, under ordinary binding, made a
retained declaration (`C.Linked.dropShadowedCommons`). A function of the
name does not shadow it: that kind conflict is refused apart
(`C.Linked.WF`'s `oneKind`). -/
def linkedOf (units : List (Profile × Program)) : Linked :=
  let ps := (units.map (·.1)).toArray
  let L : Linked :=
    { target := Target.x86_64_linux, units := units.map (·.2),
      profile := fun u => ps[u]?.getD Profile.base }
  L.dropShadowedCommons

/-- Why the units `units` (`linkedOf`) do
not pass the link check (`wfCheck`), if they do not: they do not link
(`wfCore`), or link but a declaration reaches an enumerated member
outside the slice (`Slice.memberEnumOk`), or a complex or atomic member
(`enumOK`), or a function type names two units' composites the link
check does not find compatible (`twinUnitsOK`); the message names the
first symbol at fault where its check has one (a target mismatch and
the generic fallback name none; a thread-local initialiser's names the
initialised object and the thread-local one; units at different levels
are named by `names`, in the order of `units`, each a name and a tag
that tells apart two units of one name, else by their position).
It is `none` exactly when `wfCheck` holds (`problem_eq_none`). -/
def problem (units : List (Profile × Program)) (names : List (String × String) := []) : Option String :=
  let L := linkedOf units
  -- `wfCore` once (issue #111): its result decides which diagnosis runs,
  -- so that `symOK` is not run again when only the member-type guard
  -- (`enumUnitsOK`) fails.
  -- The reference sets once, for the decision and its diagnosis.
  let U := useSets L
  let core := wfCoreWith U L
  if wfCheckWith core L then none
  else if core then some (if !enumUnitsOK L then enumProblem L
    else if !twinUnitsOK L then twinProblem L
    else if !enumTwinUnitsOK L then enumTwinProblem L else enumOutProblem L)
  else coreProblemWith U L fun u => match names[u]? with
    | some (n, t) => if (names.filter (·.1 == n)).length > 1 then s!"{n} (tag {t})" else n
    | none => s!"unit {u + 1}"

theorem coreProblemWith_ne_none (U : Array (Thunk (Std.HashSet String))) (L : Linked)
    (name : Nat → String) : coreProblemWith U L name ≠ none := by
  unfold coreProblemWith
  split
  · simp
  · intro h
    simp only at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp at h

theorem coreProblem_ne_none (L : Linked) : coreProblem L ≠ none :=
  coreProblemWith_ne_none _ L _

theorem problem_eq_none (units : List (Profile × Program)) (names : List (String × String)) :
    problem units names = none ↔ wfCheck (linkedOf units) = true := by
  -- Through `wfCheckWith` unopened, so that `problem` follows any
  -- change to it.
  unfold problem
  simp only [wfCheck, wfCore]
  generalize wfCoreWith (useSets _) (linkedOf units) = c
  cases h : wfCheckWith c (linkedOf units) <;>
    cases c <;> simp [coreProblemWith_ne_none] <;> split <;> simp

/-- Why the `main` the freestanding startup calls is not a checked `int
main(void)` (or `int main()`): `some` message unless the checked units
define a function of external linkage whose `FunctionDecl.symbol` (its
assembler name) is `main`, and every such definition has no parameters,
returns `int` and is not variadic. This is the freestanding driver's
own restriction, not the target's (`Open.CStep.boot` asks nothing of
`main`'s type): the freestanding startup (`Driver.startupAsm`) calls
the global `main` with no arguments, so a `main(int argc, char **argv)`
would read whatever the argument registers hold (PR 21's fifth review).
`int main() { ... }` passes this check (no parameters, C17 6.7.6.3p14),
but intake also needs a prototype (`Slice.checkFunType`), which a
compatible zero-parameter declaration in the unit gives it through the
frontend's composite type. The definition must be one of the units checked here (compiled
in this invocation, or replayed as a checked unit: from an object's unit
record or a frozen unit's AST record), with
external linkage (PR 21's sixth review): with none, the startup would
call a `main` that a foreign object defines, of whatever signature,
outside the theorems (a GCC object's `int main(int argc, char **argv)`
returned 0, not its argument count). -/
def mainProblem (progs : List Program) : Option String :=
  let mains := progs.flatMap fun P => P.functions.toList.filterMap fun f =>
    if f.symbol == "main" && f.linkage == .external then f.body.map (f, ·) else none
  if mains.isEmpty then
    some "a freestanding link (-nostdlib) must define 'int main(void)' in a C unit compiled by lean-cc, compiled in this invocation or replayed as a checked unit (from an object's unit record or a frozen unit's AST record); a 'main' of a foreign object is not checked"
  else match mains.find? fun (d, body) => !(body.params.isEmpty && d.type.ret.ty == .int .int && !d.type.variadic) with
  | some _ => some "a freestanding link (-nostdlib) calls 'main' with no arguments (the driver's startup code), so only 'int main(void)' is supported there"
  | none => none

end Driver.CLinkCheck
