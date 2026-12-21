/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Func
import VerifiedCC.Proof.Progress.Pres
import VerifiedCC.IR.Instr.Sem

/-!
# No volatile bytes in the objects of units that lower

The intake refuses volatile qualifiers on the objects and accesses it
checks (`Slice.sliceQuals`, `Slice.memberOk`; an unused declaration, and
an unused table entry's members, are not checked for volatile, while
the incomplete-entry check, `Slice.checkIncomplete`, covers the whole
table; a member selection, `s.m` or `p->m`, checks the containing
structure's or union's layout, `checkMember`, and arithmetic on a
pointer to a structure or union its pointee, `checkPtrComp`), so the objects the units allocate have no volatile ranges
(`C.volRanges`), which `NoVol.lean` keeps along the C operations:

* `objsNoVol_of_lower`: the parameters and locals of every definition;
* `novol_init_of`: every block of the startup memory (`IR.NoVolMem`),
  for units that lower and link (`Linked.WF`), from a valid `InitMem`,
  given that an incomplete entry of a unit's composite table has no
  members (`hinc`). An object no unit defines takes the volatile ranges
  of every declaration of it, used or not (`InitBlock.objEnv`), and the
  intake checks only the used ones; an unused one is compatible with a
  used one (`Linked.WF.sameObjType`), but `C.CompMatch` compares the
  members of complete entries only, so an incomplete entry's members are
  unconstrained by the link. `novol_init_of` takes the property that an
  incomplete entry has no members as its premise `hinc`, and its caller
  `correctAt` derives it from the intake (`Slice.checkIncomplete`,
  `check_incompleteAt`).

The route: `volRanges` of a type `t` with `hasVolatile t = false` (its
own and its array elements' qualifiers) whose structures and unions are
in a set `G` closed under `heldComps`, whose entries' members `m` have
`hasVolatile m.type = false`, is `[]` (the recursion into a member's
structures is the closure, not `hasVolatile`) (`volRanges_nil`, through
`volRangesWith_nil`, `compRanges_nil` and the memo's `compMemo_nil`).
For the slice's own entries `G` is `GoodC` (from `Slice.compOk`,
`deepAll_reach`); across units, the entries related by the link's
relation to `GoodC` ones (`transfer_closed`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

namespace VolFree

open VerifiedCC.C

/-! ### No volatile ranges -/

/-- `hasVolatile` of an array type is `false` exactly when its own and its
element type's are (an element's structures are not looked into). -/
theorem hasVolatile_array {e : QualType} {n : ArrayLen} {q : Quals} {w : Option String}
    (h : hasVolatile ⟨.array e n, q, w⟩ = false) : q.volatile = false ∧ hasVolatile e = false := by
  simpa [hasVolatile] using h

/-- A type `t` with `hasVolatile t = false` (its own and its array
elements' qualifiers) whose top-level structures and unions `tab`
gives `[]` (the memo's entries, which cover their members) has no
volatile ranges, at any size. -/
theorem volRangesWith_nil (T : Target) (cs : Array Composite) (tab : Nat → List (Nat × Nat)) :
    ∀ (t : QualType) (size : Nat), hasVolatile t = false → (∀ c ∈ topComps t, tab c = []) →
      volRangesWith T cs tab size t = []
  | ⟨.array e len, q, w⟩, size, hv, ht => by
    obtain ⟨hq, he⟩ := hasVolatile_array hv
    have ht' : ∀ c ∈ topComps e, tab c = [] := fun c hc => ht c (by simpa [topComps] using hc)
    rw [volRangesWith]
    simp only [hq, Bool.false_eq_true, ite_false]
    split
    · rename_i sz _
      split
      · rfl
      · rw [volRangesWith_nil T cs tab e sz he ht']; simp
    · simp [he]
  | ⟨.composite c, q, w⟩, size, hv, ht => by
    have hq : q.volatile = false := by simpa [hasVolatile] using hv
    simp [volRangesWith, hq, ht c (by simp [topComps])]
  | ⟨.void, q, w⟩, _, hv, _ | ⟨.int _, q, w⟩, _, hv, _ | ⟨.enum _, q, w⟩, _, hv, _
  | ⟨.float _, q, w⟩, _, hv, _ | ⟨.complex _, q, w⟩, _, hv, _ | ⟨.pointer _, q, w⟩, _, hv, _
  | ⟨.function _, q, w⟩, _, hv, _ | ⟨.nullptr, q, w⟩, _, hv, _ | ⟨.atomic .., q, w⟩, _, hv, _ => by
    have hq : q.volatile = false := by simpa [hasVolatile] using hv
    simp [volRangesWith, hq]

/-- Merging no ranges gives none. -/
theorem mergeRanges_nil (n : Nat) : mergeRanges (n + 1) [] [] = [] := by simp [mergeRanges]

/-- An entry whose members `m` have `hasVolatile m.type = false` (their
own and array elements' qualifiers; a member's own structures are the
memo's, `tab`) has no volatile ranges
when `tab` is pointwise `[]` (every arm of `compRanges`, and both folds). -/
theorem compRanges_nil (T : Target) (cs : Array Composite) {tab : Nat → List (Nat × Nat)}
    (htab : ∀ c, tab c = []) {d : Composite} (hm : ∀ m ∈ d.members.toList, hasVolatile m.type = false) :
    compRanges T cs tab d = [] := by
  have hv : ∀ (m : Member) (n : Nat), m ∈ d.members.toList → volRangesWith T cs tab n m.type = [] :=
    fun m n hm' => volRangesWith_nil T cs tab m.type n (hm m hm') (fun c _ => htab c)
  have each : ∀ rs ∈ d.members.toList.map (fun m =>
      if m.bitField.isNone then
        match typeSize T cs m.type with
        | some n => (volRangesWith T cs tab n m.type).map (shiftRange m.offset)
        | none =>
          match m.type with
          | .mk (.array _ .incomplete) _ _ =>
            (volRangesWith T cs tab (d.size - m.offset) m.type).map (shiftRange m.offset)
          | _ => if hasVolatile m.type then [(m.offset, memberEnd d m.offset)] else []
      else match m.bitField with
        | some bf =>
          if hasVolatile m.type ∧ 0 < bf.width ∧ m.name.isSome then
            [(bf.unitOffset + bf.bitPos / 8, bf.unitOffset + (bf.bitPos + bf.width + 7) / 8)]
          else []
        | none => []), rs = [] := by
    intro rs hrs
    obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hrs
    have hmv := hm m hm'
    split
    · split
      · rw [hv m _ hm']; rfl
      · split
        · rw [hv m _ hm']; rfl
        · simp [hmv]
    · split
      · simp [hmv]
      · rfl
  unfold compRanges
  simp only
  split
  · generalize hl : List.map _ _ = l at each
    have : ∀ (l : List (List (Nat × Nat))) (acc : List (Nat × Nat)), acc = [] → (∀ rs ∈ l, rs = []) →
        l.foldl (fun acc rs => mergeRanges (acc.length + rs.length + 1) acc rs) acc = [] := by
      intro l
      induction l with
      | nil => intro acc h _; exact h
      | cons x l ih =>
        intro acc hacc hx
        rw [List.foldl_cons]
        apply ih _ _ (fun rs h => hx rs (List.mem_cons_of_mem _ h))
        rw [hacc, hx x (List.mem_cons_self ..)]; rfl
    exact this l [] rfl each
  · generalize hl : List.map _ _ = l at each
    have : l.flatten = [] := List.flatten_eq_nil_iff.2 each
    rw [this]; rfl

/-! ### The memo -/

/-- Every value of the memo is `[]`. -/
def AllNil {α : Type} : NatMap (List α) → Prop
  | .nil => True
  | .node v z o => (v = none ∨ v = some []) ∧ AllNil z ∧ AllNil o

/-- A value found in an `AllNil` memo is `[]`. -/
theorem getGo_nil {α : Type} : ∀ (fuel : Nat) {m : NatMap (List α)} (n : Nat) {a : List α}, AllNil m →
    m.getGo fuel n = some a → a = []
  | _, .nil, _, _, _, h => by simp [NatMap.getGo] at h
  | 0, .node v z o, _, _, hm, h => by
    simp only [NatMap.getGo] at h
    rcases hm.1 with rfl | rfl
    · cases h
    · cases h; rfl
  | fuel + 1, .node v z o, n, _, hm, h => by
    simp only [NatMap.getGo] at h
    split at h
    · rcases hm.1 with rfl | rfl
      · cases h
      · cases h; rfl
    · split at h
      · exact getGo_nil fuel _ hm.2.1 h
      · exact getGo_nil fuel _ hm.2.2 h

/-- Inserting `[]` keeps the memo `AllNil`. -/
theorem insertGo_nil {α : Type} : ∀ (fuel : Nat) (m : NatMap (List α)) (n : Nat), AllNil m →
    AllNil (m.insertGo fuel n [])
  | 0, .nil, _, _ => ⟨.inr rfl, trivial, trivial⟩
  | 0, .node v z o, _, hm => ⟨.inr rfl, hm.2.1, hm.2.2⟩
  | fuel + 1, .nil, n, _ => by
    rw [NatMap.insertGo]
    split
    · exact ⟨.inr rfl, trivial, trivial⟩
    · split
      · exact ⟨.inl rfl, insertGo_nil fuel _ _ trivial, trivial⟩
      · exact ⟨.inl rfl, trivial, insertGo_nil fuel _ _ trivial⟩
  | fuel + 1, .node v z o, n, hm => by
    rw [NatMap.insertGo]
    split
    · exact ⟨.inr rfl, hm.2.1, hm.2.2⟩
    · split
      · exact ⟨hm.1, insertGo_nil fuel _ _ hm.2.1, hm.2.2⟩
      · exact ⟨hm.1, hm.2.1, insertGo_nil fuel _ _ hm.2.2⟩

theorem get?_nil {α : Type} {m : NatMap (List α)} (hm : AllNil m) (n : Nat) : (m.get? n).getD [] = [] := by
  cases h : m.get? n with
  | none => rfl
  | some a => exact getGo_nil _ _ hm h

theorem insert_nil {α : Type} {m : NatMap (List α)} (hm : AllNil m) (n : Nat) : AllNil (m.insert n []) :=
  insertGo_nil _ _ _ hm

/-- **`compMemo` gives `[]`** from entries of a set `G` closed under
`deps` on which `f` gives `[]` from values all `[]`: the fuel-out base
and the default are `[]`, and every value the memo keeps is `[]`
(`AllNil`), so the table `f` reads is pointwise `[]`. -/
theorem compMemo_nil {α : Type} {cs : Array Composite} {deps : Composite → List Nat}
    {f : Composite → (Nat → List α) → List α} (G : Nat → Prop)
    (hG : ∀ c d, G c → cs[c]? = some d → (∀ c' ∈ deps d, G c') ∧ f d (fun _ => []) = []) :
    ∀ (fuel c : Nat) (memo : NatMap (List α)), G c → AllNil memo →
      (compMemo cs deps f (fun _ => []) [] fuel c memo).1 = [] ∧
        AllNil (compMemo cs deps f (fun _ => []) [] fuel c memo).2
  | 0, c, memo, _, hm => by
    rw [compMemo]
    split
    · exact ⟨rfl, insert_nil hm _⟩
    · exact ⟨rfl, hm⟩
  | fuel + 1, c, memo, hc, hm => by
    rw [compMemo]
    split
    · rename_i a ha
      exact ⟨getGo_nil _ _ hm ha, hm⟩
    · split
      · exact ⟨rfl, hm⟩
      · rename_i d hd
        obtain ⟨hdeps, hf⟩ := hG c d hc hd
        have hfold : ∀ (l : List Nat) (m : NatMap (List α)), (∀ c' ∈ l, G c') → AllNil m →
            AllNil (l.foldl (fun m c' => (compMemo cs deps f (fun _ => []) [] fuel c' m).2) m) := by
          intro l
          induction l with
          | nil => intro m _ hm; exact hm
          | cons x l ih =>
            intro m hl hm
            rw [List.foldl_cons]
            exact ih _ (fun c' h => hl c' (List.mem_cons_of_mem _ h))
              (compMemo_nil G hG fuel x m (hl x (List.mem_cons_self ..)) hm).2
        have hm' := hfold (deps d) memo hdeps hm
        have htab : (fun c' => ((List.foldl (fun m c' => (compMemo cs deps f (fun _ => []) [] fuel c' m).2)
            memo (deps d)).get? c').getD []) = fun _ => [] := funext fun c' => get?_nil hm' c'
        simp only
        rw [htab, hf]
        exact ⟨rfl, insert_nil hm' _⟩

/-- **No volatile ranges** for an object of type `t` with
`hasVolatile t = false` whose structures and unions are in a set `G`
closed under `heldComps` whose entries' members `m` have
`hasVolatile m.type = false` (the closure handles the recursion)
(`volRangesWith_nil`, `compRanges_nil`, `compMemo_nil`). -/
theorem volRanges_nil {T : Target} {cs : Array Composite} (G : Nat → Prop)
    (hG : ∀ c d, G c → cs[c]? = some d →
      (∀ c' ∈ heldComps d, G c') ∧ ∀ m ∈ d.members.toList, hasVolatile m.type = false)
    {t : QualType} (hv : hasVolatile t = false) (ht : ∀ c ∈ topComps t, G c) (size : Nat) :
    volRanges T cs size t = [] := by
  unfold volRanges
  refine volRangesWith_nil T cs _ t size hv fun c hc => ?_
  exact (compMemo_nil G (fun c d hc hd => ⟨(hG c d hc hd).1, compRanges_nil T cs (fun _ => rfl) (hG c d hc hd).2⟩)
    _ c .nil (ht c hc) trivial).1

/-- `hasVolatile t = false` makes `t` itself not `volatile`. -/
theorem hasVolatile_quals {t : QualType} (h : hasVolatile t = false) : t.quals.volatile = false := by
  obtain ⟨t, q, w⟩ := t
  simp only [hasVolatile, Bool.or_eq_false_iff] at h
  exact h.1

section
variable {O : ObjType} (G : Nat → Prop)
    (hG : ∀ c d, G c → O.comps[c]? = some d →
      (∀ c' ∈ heldComps d, G c') ∧ ∀ m ∈ d.members.toList, hasVolatile m.type = false)
    (hv : hasVolatile O.type = false) (ht : ∀ c ∈ topComps O.type, G c)
include hG hv ht

/-- Along a subobject of such a type (`noVolTy_nil`): its type has
`hasVolatile = false`, its inherited qualifiers are not `volatile`, and
its top-level structures and unions are in `G`. -/
theorem sub_noVol {n p o t q} (h : Sub O n p o t q) :
    hasVolatile t = false ∧ q.volatile = false ∧ ∀ c ∈ topComps t, G c := by
  induction h with
  | self => exact ⟨hv, hasVolatile_quals hv, ht⟩
  | @member p o c qc w q d i mb _ hd hm _ ih =>
    obtain ⟨-, hq, hc⟩ := ih
    have hG' := hG c d (hc c (by simp [topComps])) hd
    have hmem : mb ∈ d.members.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hm)
    have hmv := hG'.2 mb hmem
    exact ⟨hmv, by simp [Quals.union, hasVolatile_quals hmv, hq],
      fun c' hc' => hG'.1 c' (List.mem_flatMap.2 ⟨mb, hmem, hc'⟩)⟩
  | elem _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hh, hq, hc⟩ := ih
    obtain ⟨-, he⟩ := hasVolatile_array hh
    exact ⟨he, by simp [Quals.union, hasVolatile_quals he, hq], fun c hc' => hc c (by simpa [topComps] using hc')⟩

/-- **No volatile bit** (`C.VolatileAt`, at any size) in an object of a
type `t` with `hasVolatile t = false` whose structures and unions are in
a set `G` closed under `heldComps` whose entries' members `m` have
`hasVolatile m.type = false`: no leaf of it is `volatile` (`sub_noVol`).
The one route from the intake's refusal of volatile qualifiers to the
startup memory's and the activations' blocks (`novol_init_of`,
`objsNoVol_of_lower`). -/
theorem noVolTy_nil : IR.NoVolTy (.declared O) := by
  rintro n j k ⟨⟨p, o, t, q, hl⟩, hall⟩
  have hq := hall p o t q hl
  have hq' : q.volatile = false := by
    cases hl with
    | scalar hs => exact (sub_noVol G hG hv ht hs).2.1
    | @bitField p o c qc w q d i mb bf j k hs hd hm =>
      obtain ⟨-, hq₀, hc⟩ := sub_noVol G hG hv ht hs
      have hmv := (hG c d (hc c (by simp [topComps])) hd).2 mb
        (Array.mem_toList_iff.2 (Array.mem_of_getElem? hm))
      simp [Quals.union, hasVolatile_quals hmv, hq₀]
    | pad hs => exact (sub_noVol G hG hv ht hs).2.1
    | unionRepr hs => exact (sub_noVol G hG hv ht hs).2.1
    | tail => rfl
  rw [hq] at hq'; cases hq'
end

/-! ### The slice's structures and unions -/

open VerifiedCC.Proof.WellTyped (Good Reach Edge deepAll_reach heldComp_ty hasVolatile_eq good_of_object
  good_of_comp good_of_flt)

/-- Entry `c` and every entry it holds by value, at any depth, are of
the slice (`compShallowOk`; what `deepAll_reach` gives of `compOk`). -/
def GoodC (cs : Array Composite) (c : Nat) : Prop :=
  ∀ c', Reach cs c c' → ∃ d, cs[c']? = some d ∧ Frontend.Slice.compShallowOk cs d = true

/-- `C.topComps` and the slice's `QualType.heldComp?` name the same
entry, so a member's top-level entry is an `Edge`. -/
theorem heldComp_of_topComps : ∀ {t : QualType} {c : Nat}, c ∈ topComps t →
    Frontend.Slice.QualType.heldComp? t = some c
  | ⟨.array e _, _, _⟩, c, h => by
    simp only [topComps] at h
    simp only [Frontend.Slice.QualType.heldComp?, Frontend.Slice.CType.heldComp?]
    exact heldComp_of_topComps h
  | ⟨.composite c', _, _⟩, c, h => by
    simp only [topComps, List.mem_singleton] at h
    subst h; rfl
  | ⟨.void, _, _⟩, _, h | ⟨.int _, _, _⟩, _, h | ⟨.enum _, _, _⟩, _, h
  | ⟨.float _, _, _⟩, _, h | ⟨.complex _, _, _⟩, _, h | ⟨.pointer _, _, _⟩, _, h
  | ⟨.function _, _, _⟩, _, h | ⟨.nullptr, _, _⟩, _, h | ⟨.atomic .., _, _⟩, _, h => by
    simp [topComps] at h

/-- Each immediate member type of a structure or union of the slice
(`memberOk`) has `hasVolatile = false`: its own and its array elements'
qualifiers. A member's structures and unions are checked in turn by
`GoodC`, not here. -/
theorem shallow_members {cs : Array Composite} {d : Composite} (h : Frontend.Slice.compShallowOk cs d = true) :
    ∀ m ∈ d.members.toList, hasVolatile m.type = false := by
  intro m hm
  simp only [Frontend.Slice.compShallowOk, Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.2 m (Array.mem_toList_iff.1 hm)
  simp only [Frontend.Slice.memberOk, Bool.and_eq_true, Bool.not_eq_true'] at this
  rw [hasVolatile_eq]; exact this.1.1.1.1.2

/-- `GoodC` is closed under `heldComps`, and its entries' immediate
member types have `hasVolatile = false` (the closure covers the
members' own structures and unions). -/
theorem goodC_closed {cs : Array Composite} {c : Nat} {d : Composite} (hc : GoodC cs c) (hd : cs[c]? = some d) :
    (∀ c' ∈ heldComps d, GoodC cs c') ∧ ∀ m ∈ d.members.toList, hasVolatile m.type = false := by
  obtain ⟨d', hd', hok⟩ := hc c (.refl c)
  rw [hd] at hd'; cases hd'
  refine ⟨fun c' hc' c'' hr => ?_, shallow_members hok⟩
  obtain ⟨m, hm, hmc⟩ := List.mem_flatMap.1 hc'
  exact hc c'' (.step ⟨d, hd, m, hm, heldComp_of_topComps hmc⟩ hr)

/-- The top-level entries of a `Good` type are `GoodC`. -/
theorem good_topComps {cs : Array Composite} {t : QualType} (h : Good cs t) : ∀ c ∈ topComps t, GoodC cs c :=
  fun c hc => h.2 c (by rw [← heldComp_ty]; exact heldComp_of_topComps hc)

/-- **An object of a `Good` type has no volatile ranges.** -/
theorem volRanges_good {T : Target} {cs : Array Composite} {t : QualType} (h : Good cs t) (size : Nat) :
    volRanges T cs size t = [] :=
  volRanges_nil (GoodC cs) (fun _ _ hc hd => goodC_closed hc hd) h.1 (good_topComps h) size

/-- **An object of a `Good` type has no volatile bit.** -/
theorem noVolTy_good {O : ObjType} (h : Good O.comps O.type) : IR.NoVolTy (.declared O) :=
  noVolTy_nil (GoodC O.comps) (fun _ _ hc hd => goodC_closed hc hd) h.1 (good_topComps h)

/-! ### The intake -/

open Frontend Frontend.Slice
open SliceCheck (rej_append isEmpty_append reject_ne foldl_empty foldl_empty' check_functionAt
  checkFunction_factsAt)

/-- An object type `checkObjTy` admits, at either flag, whose structures
and unions `checkCompObj` admits, is `Good`. -/
theorem good_of_checks {fl : Bool} {cs : Array Composite} {loc loc' : SrcPos} {what what' : String} {q : QualType}
    {al : Nat} (h1 : (checkObjTy loc what q fl).rejections.isEmpty = true)
    (h2 : (checkCompObj cs loc' what' q al).rejections.isEmpty = true) : Good cs q := by
  unfold checkObjTy at h1
  cases ho : QualType.object? q with
  | some tn => exact (good_of_object ho).1
  | none =>
    rw [ho] at h1
    cases hco : QualType.compObject? q with
    | some cn =>
      unfold checkCompObj at h2
      rw [hco] at h2
      simp only at h2
      split at h2
      · rename_i hok; exact good_of_comp hco hok
      · simp [reject_ne] at h2
    | none =>
      rw [hco] at h1
      cases fl with
      | false => simp [reject_ne] at h1
      | true =>
        simp only at h1
        cases hk : QualType.flt? q with
        | some k => exact good_of_flt hk
        | none => rw [hk] at h1; simp [reject_ne] at h1

/-- Equal C qualifiers (`Quals.cvr`, compared with `==` by `qtCompatIn`)
have the same `volatile`. -/
theorem cvr_volatile {a b : Quals} (h : (a.cvr == b.cvr) = true) : a.volatile = b.volatile := by
  obtain ⟨c, v, r, al⟩ := a
  obtain ⟨c', v', r', al'⟩ := b
  revert h
  show instBEqQuals.beq _ _ = true → _
  unfold instBEqQuals.beq
  simp only [Quals.cvr, Bool.and_eq_true, beq_iff_eq]
  exact fun h => h.2.1

/-! ### Compatible types across units -/

/-- `qtCompatIn`: equal `volatile`, and compatible unqualified types. -/
theorem qt_parts {R : Nat → Nat → Bool} {E : EnumCmp} {a b : QualType} (h : qtCompatIn R E a b = true) :
    a.quals.volatile = b.quals.volatile ∧ tyCompatIn R E a.ty b.ty = true := by
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [qtCompatIn, Bool.and_eq_true] at h
  exact ⟨cvr_volatile h.1, h.2⟩

/-- **Outer and element qualifiers transfer across compatible types**
(`tyCompatIn`, whose arrays compare their elements' qualifiers): `a`'s
own and array elements' `volatile` agree with `b`'s, and its structures
and unions are related by `R`. It says nothing of their members (an
unqualified structure with a volatile member has `hasVolatile = false`
at its outer type): `transfer_closed` supplies the members, and
`volRanges_compat` the empty ranges. Precisely: `hasVolatile a = false`
if `hasVolatile b = false`, and `a`'s top structures and unions are
related by `R` to `b`'s. -/
theorem compat_transfer {R : Nat → Nat → Bool} {E : EnumCmp} : ∀ {a b : QualType},
    a.quals.volatile = b.quals.volatile → tyCompatIn R E a.ty b.ty = true → hasVolatile b = false →
      hasVolatile a = false ∧ ∀ c ∈ topComps a, ∃ c' ∈ topComps b, R c c' = true
  | ⟨.array ea na, qa, wa⟩, ⟨tb, qb, wb⟩, hq, ht, hb => by
    cases tb with
    | array eb nb =>
      simp only [QualType.ty, tyCompatIn, Bool.and_eq_true] at ht
      obtain ⟨hq', ht'⟩ := qt_parts ht.1
      obtain ⟨hqb, heb⟩ := hasVolatile_array hb
      obtain ⟨h1, h2⟩ := compat_transfer hq' ht' heb
      simp only [QualType.quals] at hq
      refine ⟨by simp [hasVolatile, hq, hqb, h1], fun c hc => ?_⟩
      simp only [topComps] at hc ⊢
      exact h2 c hc
    | _ => simp [QualType.ty, tyCompatIn] at ht
  | ⟨.composite ca, qa, wa⟩, ⟨tb, qb, wb⟩, hq, ht, hb => by
    cases tb with
    | composite cb =>
      simp only [QualType.ty, tyCompatIn] at ht
      have : qb.volatile = false := by simpa [hasVolatile] using hb
      simp only [QualType.quals] at hq
      refine ⟨by simp [hasVolatile, hq, this], fun c hc => ?_⟩
      simp only [topComps, List.mem_singleton] at hc ⊢
      subst hc; exact ⟨cb, rfl, ht⟩
    | _ => simp [QualType.ty, tyCompatIn] at ht
  | ⟨.void, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb | ⟨.int _, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb
  | ⟨.enum _, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb | ⟨.float _, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb
  | ⟨.complex _, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb | ⟨.pointer _, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb
  | ⟨.function _, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb | ⟨.nullptr, qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb
  | ⟨.atomic .., qa, _⟩, ⟨tb, qb, _⟩, hq, _, hb => by
    have : qb.volatile = false := by
      revert hb; cases tb <;> simp +contextual [hasVolatile]
    simp only [QualType.quals] at hq
    exact ⟨by simp [hasVolatile, hq, this], fun c hc => by simp [topComps] at hc⟩

/-- Every element of `ms` is matched by some element of `σ` when the
zip of equal-length lists satisfies `p`. -/
theorem zip_all {p : Member × Member → Bool} : ∀ {ms σ : List Member}, ms.length = σ.length →
    (ms.zip σ).all p = true → ∀ m ∈ ms, ∃ m' ∈ σ, p (m, m') = true
  | [], _, _, _, m, hm => nomatch hm
  | x :: ms, y :: σ, hl, h, m, hm => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨y, List.mem_cons_self .., h.1⟩
    · obtain ⟨m', h1, h2⟩ := zip_all (by simpa using hl) h.2 m hm
      exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩
  | _ :: _, [], hl, _, _, _ => by simp at hl

/-- The members of complete compatible entries correspond (`CompMatch`:
in order for a structure, through a reordering for a union). -/
theorem compMatch_members {R : Nat → Nat → Bool} {E : EnumCmp} {e₁ e₂ : Composite} (h : CompMatch R E e₁ e₂)
    (hc : (e₁.complete && e₂.complete) = true) :
    ∀ m ∈ e₁.members.toList, ∃ m' ∈ e₂.members.toList, memberMatch R E m m' = true := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, -, h⟩ := h hc
  split at h
  · obtain ⟨σ, hp, hl, hall⟩ := h
    intro m hm
    obtain ⟨m', h1, h2⟩ := zip_all (p := fun mm => memberMatch R E mm.1 mm.2) hl hall m hm
    exact ⟨m', hp.mem_iff.1 h1, h2⟩
  · obtain ⟨hs, hall⟩ := h
    exact zip_all (p := fun mm => memberMatch R E mm.1 mm.2) (by simpa using hs) hall

/-- The entries of unit `u₁`'s table related by `R` to entries of the
slice in unit `u₀`'s are closed under `heldComps`, with no volatile
member, given that an incomplete entry of `u₁`'s has no members
(`hinc`): `CompMatch` compares the members of complete entries only. -/
theorem transfer_closed {cs₁ cs₀ : Array Composite} {R : Nat → Nat → Bool} {E : EnumCmp}
    (hR : ∀ a b, R a b = true → ∃ c c', cs₁[a]? = some c ∧ cs₀[b]? = some c' ∧ CompMatch R E c c')
    (hinc : ∀ (c : Nat) (e : Composite), cs₁[c]? = some e → e.complete = false → e.members = #[]) :
    ∀ c d, (∃ c', R c c' = true ∧ GoodC cs₀ c') → cs₁[c]? = some d →
      (∀ c' ∈ heldComps d, ∃ c'', R c' c'' = true ∧ GoodC cs₀ c'') ∧
        ∀ m ∈ d.members.toList, hasVolatile m.type = false := by
  intro c d ⟨c', hr, hg⟩ hd
  obtain ⟨e₁, e₂, h₁, h₂, hm⟩ := hR c c' hr
  rw [hd] at h₁; cases h₁
  obtain ⟨e₂', h₂', hok⟩ := hg c' (.refl _)
  rw [h₂] at h₂'; cases h₂'
  cases hcomp : d.complete with
  | false =>
    have hmem := hinc c d hd hcomp
    refine ⟨fun c₁ hc₁ => ?_, fun m hm' => ?_⟩
    · simp [heldComps, hmem] at hc₁
    · simp [hmem] at hm'
  | true =>
    have he₂ : e₂.complete = true := by
      simp only [Frontend.Slice.compShallowOk, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.1.1
    have hcm := compMatch_members hm (by simp [hcomp, he₂])
    have hpair : ∀ m ∈ d.members.toList, ∃ m' ∈ e₂.members.toList, hasVolatile m.type = false ∧
        ∀ c₁ ∈ topComps m.type, ∃ c₂ ∈ topComps m'.type, R c₁ c₂ = true := by
      intro m hm'
      obtain ⟨m', hm'', hmm⟩ := hcm m hm'
      simp only [memberMatch, Bool.and_eq_true] at hmm
      obtain ⟨hq, ht⟩ := qt_parts hmm.2
      exact ⟨m', hm'', compat_transfer hq ht (shallow_members hok m' hm'')⟩
    refine ⟨fun c₁ hc₁ => ?_, fun m hm' => ?_⟩
    · obtain ⟨m, hm', hmc⟩ := List.mem_flatMap.1 hc₁
      obtain ⟨m', hm'', -, htc⟩ := hpair m hm'
      obtain ⟨c₂, hc₂, hr₂⟩ := htc c₁ hmc
      exact ⟨c₂, hr₂, (goodC_closed hg h₂).1 c₂ (List.mem_flatMap.2 ⟨m', hm'', hc₂⟩)⟩
    · obtain ⟨-, -, hv, -⟩ := hpair m hm'
      exact hv

/-- **An object declared with a type compatible with a `Good` one has no
volatile ranges** (`compat_transfer`, `transfer_closed`), given that the
declaring table's incomplete entries list no members (`hinc`):
`CompMatch` compares members only when both entries are complete
(C17 6.2.7p1, 6.7.2.3p4), so an incomplete entry's members are not
constrained by the match. -/
theorem volRanges_compat {T : Target} {cs₁ cs₀ : Array Composite} {R : Nat → Nat → Bool} {E : EnumCmp}
    (hR : ∀ a b, R a b = true → ∃ c c', cs₁[a]? = some c ∧ cs₀[b]? = some c' ∧ CompMatch R E c c')
    (hinc : ∀ (c : Nat) (e : Composite), cs₁[c]? = some e → e.complete = false → e.members = #[])
    {a b : QualType} (hq : a.quals.volatile = b.quals.volatile) (ht : tyCompatIn R E a.ty b.ty = true)
    (hb : Good cs₀ b) (size : Nat) : volRanges T cs₁ size a = [] := by
  obtain ⟨h1, h2⟩ := compat_transfer hq ht hb.1
  refine volRanges_nil (fun c => ∃ c', R c c' = true ∧ GoodC cs₀ c') (transfer_closed hR hinc) h1
    (fun c hc => ?_) size
  obtain ⟨c', hc', hr⟩ := h2 c hc
  exact ⟨c', hr, good_topComps hb c' hc'⟩

/-- **An object declared with a type compatible with a `Good` one has no
volatile bit** (`compat_transfer`, `transfer_closed`), given that the
declaring table's incomplete entries list no members (`hinc`), as
`volRanges_compat`. -/
theorem noVolTy_compat {O : ObjType} {cs₀ : Array Composite} {R : Nat → Nat → Bool} {E : EnumCmp}
    (hR : ∀ a b, R a b = true → ∃ c c', O.comps[a]? = some c ∧ cs₀[b]? = some c' ∧ CompMatch R E c c')
    (hinc : ∀ (c : Nat) (e : Composite), O.comps[c]? = some e → e.complete = false → e.members = #[])
    {b : QualType} (hq : O.type.quals.volatile = b.quals.volatile) (ht : tyCompatIn R E O.type.ty b.ty = true)
    (hb : Good cs₀ b) : IR.NoVolTy (.declared O) := by
  obtain ⟨h1, h2⟩ := compat_transfer hq ht hb.1
  refine noVolTy_nil (fun c => ∃ c', R c c' = true ∧ GoodC cs₀ c') (transfer_closed hR hinc) h1 (fun c hc => ?_)
  obtain ⟨c', hc', hr⟩ := h2 c hc
  exact ⟨c', hr, good_topComps hb c' hc'⟩

/-! ### The units that lower -/

open SliceRefs

/-- Each unit of a list that lowers lowers (`SliceFacts.lowerAt_unit`). -/
theorem unit_lowers {fl : Bool} {ps : List Program} {us : List Lc.Unit} (hl : ps.mapM (lowerAt fl) = .ok us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) : ∃ U, lowerAt fl P = .ok U := by
  rcases pw_getElem? (forall₂_of_mapM hl) u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
  · rw [h1] at hP; cases hP
  · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩

/-- A unit that lowers is in the slice at the flag (`sourceCheckAt`). -/
theorem inSlice_of_lowers {fl : Bool} {ps : List Program} {us : List Lc.Unit} (hl : ps.mapM (lowerAt fl) = .ok us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) : InSliceAt fl P := by
  obtain ⟨U, hU⟩ := unit_lowers hl hP
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  exact (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1

/-- The structure and union part of `Slice.checkAt fl`. -/
theorem check_compsAt {fl : Bool} {p : Program} (h : InSliceAt fl p) :
    (checkComps p (fun s => (defsOf fl p).refs.contains s) fl).rejections.isEmpty = true := by
  unfold InSliceAt checkAt at h
  simp only [isEmpty_append] at h
  exact h.1.1.2

/-- `WellTyped.global_checked` at the flag `fl`: an object the unit
defines, or declares and uses, passes `checkGlobal` and `compGlobal`. -/
theorem global_checkedAt {fl : Bool} {p : Program} (h : InSliceAt fl p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hc : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true) :
    (checkGlobal g fl).rejections.isEmpty = true ∧ (compGlobal p.composites p.functions g).rejections.isEmpty = true := by
  obtain ⟨hd, hdc⟩ := check_parts h
  have hused : (g.status == .declaration) = true → (defsOf fl p).refs.contains g.symbol = true := by
    intro hdecl
    have hu : g.symbol ∈ C.usedSyms p := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · simp [bne, hdecl] at hc
      · exact hc
    exact Array.contains_iff_mem.2 (used_refs h _ hu)
  constructor
  · by_cases hdecl : (g.status == .declaration) = true
    · unfold declsOf at hdc
      rw [rej_append, isEmpty_append] at hdc
      have hgs := hdc.1
      rw [← Array.foldl_toList] at hgs
      have := (foldl_empty _ (fun g => if g.status == .declaration && (defsOf fl p).refs.contains g.symbol
        then (checkGlobal g fl).rejections else #[]) (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
      have hm : g.symbol ∈ (defsOf fl p).refs := by simpa using hused hdecl
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hdecl, hm]))] at this
      exact this
    · unfold defsOf at hd
      rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hd
      have hgs := hd.1.1
      rw [← Array.foldl_toList] at hgs
      have := (foldl_empty _ (fun g => if g.status == .declaration then #[] else (checkGlobal g fl).rejections)
        (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
      simpa [hdecl] using this
  · have hcc := check_compsAt h
    unfold checkComps at hcc
    rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
    have hgs := hcc.1.1
    rw [← Array.foldl_toList] at hgs
    have := (foldl_empty _ (fun g => if g.status != .declaration || (defsOf fl p).refs.contains g.symbol
      then (compGlobal p.composites p.functions g).rejections else #[]) (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
    have hc' : (g.status != .declaration || (defsOf fl p).refs.contains g.symbol) = true := by
      by_cases hdecl : (g.status == .declaration) = true
      · have hm : g.symbol ∈ (defsOf fl p).refs := by simpa using hused hdecl
        simp [hm]
      · have : (g.status != .declaration) = true := by simpa [bne] using hdecl
        simp [this]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc')] at this
    exact this

/-- **A kept global of a unit in the slice has a `Good` type**
(`global_checkedAt`, `good_of_checks`). -/
theorem global_good {fl : Bool} {p : Program} (h : InSliceAt fl p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hc : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true) : Good p.composites g.type := by
  obtain ⟨h1, h2⟩ := global_checkedAt h hg hc
  unfold checkGlobal at h1
  simp only [rej_append, isEmpty_append] at h1
  unfold compGlobal at h2
  rw [rej_append, isEmpty_append] at h2
  exact good_of_checks h1.1.1.1.1.1.1.1 h2.1

/-- **The parameters and locals of a definition of a unit in the slice
have `Good` types** (`checkLocal`, and `compFunction`'s `checkCompObj`). -/
theorem def_vars_good {fl : Bool} {P : Program} (hc : InSliceAt fl P) {d : FunctionDecl} {b : FunctionBody}
    (hd : d ∈ P.functions.toList) (hb : d.body = some b) :
    ∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList, Good P.composites v.type := by
  have hcf := check_functionAt hc hd (by simp [hb])
  have hps := (checkFunction_factsAt hb hcf).2
  have hls : ∀ v ∈ b.locals.toList, (checkLocal d.name v fl).rejections.isEmpty = true := by
    simp only [checkFunction, hb, rej_append, isEmpty_append] at hcf
    obtain ⟨-, ⟨⟨⟨⟨-, -⟩, hls⟩, -⟩, -⟩⟩ := hcf
    rw [← Array.foldl_toList] at hls
    exact (foldl_empty _ (fun v => (checkLocal d.name v fl).rejections) (fun acc v => rfl) _ _ hls).2
  have hcc := check_compsAt hc
  unfold checkComps at hcc
  rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
  have hfs := hcc.1.2
  rw [← Array.foldl_toList] at hfs
  have hcomp := (foldl_empty _ (fun f => (compFunction P.composites P.functions f fl).rejections)
    (fun acc f => rej_append _ _) _ _ hfs).2 d hd
  unfold compFunction at hcomp
  simp only [hb, rej_append, isEmpty_append] at hcomp
  obtain ⟨⟨hvo, -⟩, -⟩ := hcomp
  have hvo := (foldl_empty _ (fun v : LocalVar => (checkCompObj P.composites v.loc
      s!"'{v.name}' in '{d.name}'" v.type v.align).rejections) (fun acc v => rej_append _ _) _ _ hvo).2
  intro v hv
  have hloc : (checkLocal d.name v fl).rejections.isEmpty = true := by
    rcases List.mem_append.1 hv with h | h
    · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h
      exact (hps pa hpa).1
    · exact hls v h
  unfold checkLocal at hloc
  simp only [rej_append, isEmpty_append] at hloc
  exact good_of_checks hloc.1.2 (hvo v hv)

/-! ### Declarations of a symbol -/

/-- The units `unitsOf` gives are the link's (`SliceFacts.unitsOf_get`). -/
theorem unitsOf_get' {L : Linked} {s : Sym} {u : Nat} {P : Program} (h : (u, P) ∈ L.unitsOf s) :
    L.units[u]? = some P := by
  unfold Linked.unitsOf at h
  split at h
  · split at h
    · rename_i hP
      rw [List.mem_singleton] at h; cases h
      exact hP
    · cases h
  · obtain ⟨⟨P', u'⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact List.mk_mem_zipIdx_iff_getElem?.1 hm

/-- A unit may declare the symbols it names. -/
theorem mem_unitsOf {L : Linked} {u : Nat} {P : Program} (hP : L.units[u]? = some P) (name : String)
    (l : Linkage) : (u, P) ∈ L.unitsOf (symOf u name l) := by
  by_cases hl : l = .external
  · subst hl
    unfold Linked.unitsOf symOf
    exact List.mem_map.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, rfl⟩
  · simp [Linked.unitsOf, symOf, hl, hP]

/-- A declaration of an object is a global of its unit. -/
theorem objDecls_mem {L : Linked} {s : Sym} {d : Nat × GlobalVar} (h : d ∈ L.objDecls s) :
    ∃ P, L.units[d.1]? = some P ∧ d.2 ∈ P.globals.toList := by
  unfold Linked.objDecls at h
  obtain ⟨⟨u', P⟩, hu, hg⟩ := List.mem_flatMap.1 h
  obtain ⟨g', hg', he⟩ := List.mem_map.1 hg
  subst he
  exact ⟨P, unitsOf_get' hu, (List.mem_filter.1 hg').1⟩

/-- A unit's global is a declaration of its symbol. -/
theorem mem_objDecls {L : Linked} {u : Nat} {P : Program} (hP : L.units[u]? = some P) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) : (u, g) ∈ L.objDecls (symOf u g.symbol g.linkage) :=
  List.mem_flatMap.2 ⟨(u, P), mem_unitsOf hP _ _, List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, decide_eq_true rfl⟩, rfl⟩⟩

/-- A unit's function is a declaration of its symbol. -/
theorem mem_funDecls {L : Linked} {u : Nat} {P : Program} (hP : L.units[u]? = some P) {f : FunctionDecl}
    (hf : f ∈ P.functions.toList) : (u, f) ∈ L.funDecls (symOf u f.symbol f.linkage) :=
  List.mem_flatMap.2 ⟨(u, P), mem_unitsOf hP _ _, List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, decide_eq_true rfl⟩, rfl⟩⟩

/-- **An object symbol of the link has a kept declaration**: one its unit
defines, or declares and uses (`unitSyms`, from which `Linked.syms`
comes; not a function's, `Linked.WF.oneKind`). -/
theorem kept_decl {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms) (hne : L.objDecls s ≠ []) :
    ∃ d₀ ∈ L.objDecls s, ∃ P, L.units[d₀.1]? = some P ∧ d₀.2 ∈ P.globals.toList ∧
      (d₀.2.status != .declaration || (usedSyms P).contains d₀.2.symbol) = true := by
  have hs' := hs
  unfold Linked.syms at hs'
  rw [Progress.mem_dedup] at hs'
  obtain ⟨⟨P, u⟩, hpu, hsu⟩ := List.mem_flatMap.1 hs'
  have hP : L.units[u]? = some P := List.mk_mem_zipIdx_iff_getElem?.1 hpu
  unfold unitSyms at hsu
  rcases List.mem_append.1 hsu with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    obtain ⟨hgm, hk⟩ := List.mem_filter.1 hg
    exact ⟨(u, g), mem_objDecls hP hgm, P, hP, hgm, hk⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    have hfm := (List.mem_filter.1 hf).1
    rcases hwf.oneKind _ hs with h0 | h0
    · exact absurd h0 hne
    · have := mem_funDecls hP hfm
      rw [h0] at this; cases this

end VolFree

open VolFree in
/-- **The objects of the definitions of units that lower have no
volatile bit**: their types are `Good` (`def_vars_good`, from
`Slice.checkLocal` and `Slice.compFunction`), so `noVolTy_good`. -/
theorem objsNoVol_of_lower {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
    (hl : ps.mapM (lowerAt fl) = .ok us) :
    ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
      ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList,
        IR.NoVolTy ((srcL ps).declTy u v.type) := by
  intro u sym d body hd v hv
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
  have hg : WellTyped.Good ((srcL ps).comps u) v.type := by
    rw [CStep.comps_of_unit hP]; exact def_vars_good (inSlice_of_lowers hl hP) hmem hb v hv
  exact noVolTy_good hg

open VolFree in
/-- **The startup memory's blocks have no volatile bit** (`NoVolMem`),
for units that lower and link (`Linked.WF`, which gives the
compatibility of an object's declarations across units, C17 6.2.7p2),
from a valid startup memory (`InitMem`), given that every incomplete
entry of the units' composite tables has no members (`hinc`, taken
explicitly; `correctAt` derives it from the intake,
`check_incompleteAt`). A function's block and the environment's own
storage have no declared type (`InitBlock`, `EnvStatic`), and a string
literal's is an array of characters (`strTy`); a unit's object is a kept
global (`global_good`); an object no unit defines has the declared type
of one of its declarations, used or not, each compatible with a kept
one (`kept_decl`, `Linked.WF.sameObjType`, `noVolTy_compat`). -/
theorem novol_init_of {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {m₀ : C.Mem}
    (hl : ps.mapM (lowerAt fl) = .ok us) (hwf : (srcL ps).WF) (hm : C.InitMem (srcL ps) m₀)
    (hinc : ∀ P ∈ ps, ∀ e ∈ P.composites.toList, e.complete = false → e.members = #[]) :
    IR.NoVolMem m₀ := by
  intro b blk hb
  apply IR.NoVolTy.block
  by_cases hs : b < (srcL ps).syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    have hsym : (srcL ps).syms[b] ∈ (srcL ps).syms := List.getElem_mem hs
    cases hib with
    | fnUnit _ _ _ _ _ hty => rw [hty]; trivial
    | fnEnv _ _ _ _ _ _ hty => rw [hty]; trivial
    | @objUnit u g n bs _ hd _ _ _ _ _ _ _ hty =>
      rw [hty]
      have hmem : (u, g) ∈ (srcL ps).objDefs (srcL ps).syms[b] := by rw [hd]; exact List.mem_singleton_self _
      obtain ⟨hdecl, hdef⟩ := List.mem_filter.1 hmem
      obtain ⟨P, hP, hg⟩ := objDecls_mem hdecl
      have hgood : WellTyped.Good ((srcL ps).comps u) g.type := by
        rw [CStep.comps_of_unit hP]
        exact global_good (inSlice_of_lowers hl hP) hg (Bool.or_eq_true_iff.2 (.inl hdef))
      exact noVolTy_good hgood
    | @objEnv u g _ hd0 _ _ _ _ _ _ _ _ hdt =>
      obtain ⟨d, hd, hdty, -⟩ := hdt
      rw [hdty]
      obtain ⟨d₀, hd₀, P₀, hP₀, hg₀, hk₀⟩ := kept_decl hwf hsym (List.ne_nil_of_mem hd0)
      have hgood : WellTyped.Good ((srcL ps).comps d₀.1) d₀.2.type := by
        rw [CStep.comps_of_unit hP₀]; exact global_good (inSlice_of_lowers hl hP₀) hg₀ hk₀
      obtain ⟨hcvr, R, hR, -, hty⟩ := hwf.sameObjType _ hsym d hd d₀ hd₀
      obtain ⟨P₁, hP₁, -⟩ := objDecls_mem hd
      have hq := congrArg Quals.volatile hcvr
      refine noVolTy_compat (b := d₀.2.type) hR ?_ hq hty hgood
      intro c e hce hcomp
      rw [CStep.comps_of_unit hP₁] at hce
      exact hinc P₁ (List.mem_of_getElem? hP₁) e (Array.mem_toList_iff.2 (Array.mem_of_getElem? hce)) hcomp
  · by_cases hss : b < (srcL ps).syms.length + (srcL ps).strs.length
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have hlt : i < (srcL ps).strs.length := Nat.lt_of_add_lt_add_left hss
      obtain ⟨blk', hb', -, -, -, -, hty⟩ := hm.strs i _ (List.getElem?_eq_getElem hlt)
      rw [hb] at hb'; cases hb'
      rw [hty]
      exact noVolTy_nil (fun _ => False) (fun _ _ h => h.elim) (by simp [strTy, hasVolatile])
        (by simp [strTy, topComps])
    by_cases hn : b < m₀.next
    · obtain ⟨blk', hb', hst⟩ := hm.envStatic b (Nat.le_of_not_lt hss) hn
      rw [hb] at hb'; cases hb'
      rw [hst.2.2.2.2.2.2]; trivial
    · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb


end VerifiedCC.Proof.Lower
