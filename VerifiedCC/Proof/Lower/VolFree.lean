/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Func
import VerifiedCC.Proof.Progress.Pres
import VerifiedCC.IR.Instr.Sem
import VerifiedCC.Proof.Lower.NoVol
import VerifiedCC.C.ObjDefs
import VerifiedCC.Proof.Lower.AutoVol

/-!
# No volatile bytes in the objects of units that lower

The intake refuses volatile qualifiers on the objects and accesses it
checks (`Slice.sliceQuals`, `Slice.memberOk`; an unused declaration, and
an unused table entry's members, are not checked for volatile, while
the incomplete-entry check, `Slice.checkIncomplete`, covers the whole
table; a member selection, `s.m` or `p->m`, checks the containing
structure's or union's layout, `checkMember`, and arithmetic on a
pointer to a structure or union its pointee, `checkPtrComp`), so the
objects the units allocate have no volatile bit (`C.TyNoVol`, of
`C.VolatileAt`), which `NoVol.lean` keeps along the C operations:

* `objsNoVol_of_lower`: the parameters and locals of every definition
  with no volatile part (since the third volatile flip the others are
  automatic volatile objects, `objsVolOK_objs_of_lower`);
* `global_good`: a kept global has a `Good` type or, since c-2c admits
  volatile objects of static storage duration, a volatile part
  (`Admit.globals`; the startup memory's blocks are `DesigMem.volDeclOK_init`'s).

The route: a type `t` with `hasVolatile t = false` (its own and its
array elements' qualifiers) whose structures and unions are in a set
`G` closed under `heldComps`, whose entries' members `m` have
`hasVolatile m.type = false`, has no volatile bit (`C.VolFree.noVolTy_nil`,
by induction on `C.Sub`: the recursion into a member's structures is the
closure, not `hasVolatile`). For the slice's own entries `G` is `GoodC`
(from `Slice.compOk`, `deepAll_reach`); across units, the entries related
by the link's relation to `GoodC` ones (`transfer_closed`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

variable {bf : Bool}

namespace VolFree

open VerifiedCC.C
open VerifiedCC.C.VolFree (hasVolatile_array hasVolatile_quals noVolTy_nil)

/-! ### The slice's structures and unions -/

open VerifiedCC.Proof.WellTyped (Good Reach Edge deepAll_reach heldComp_ty hasVolatile_eq good_of_object
  good_of_comp good_of_flt)

/-- Entry `c` and every entry it holds by value, at any depth, are of
the slice (`compShallowOk`; what `deepAll_reach` gives of `compOk`). -/
def GoodC (cs : Array Composite) (es : Array EnumInfo) (c : Nat) : Prop :=
  ∀ c', Reach cs c c' → ∃ d, cs[c']? = some d ∧ Frontend.Slice.compShallowOk cs es d = true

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
theorem shallow_members {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {d : Composite} (h : Frontend.Slice.compShallowOk cs es d = true) :
    ∀ m ∈ d.members.toList, hasVolatile m.type = false := by
  intro m hm
  simp only [Frontend.Slice.compShallowOk, Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.2 m (Array.mem_toList_iff.1 hm)
  simp only [Frontend.Slice.memberOk, Bool.and_eq_true, Bool.not_eq_true'] at this
  rw [hasVolatile_eq]; exact this.1.1.1.1.2

/-- `GoodC` is closed under `heldComps`, and its entries' immediate
member types have `hasVolatile = false` (the closure covers the
members' own structures and unions). -/
theorem goodC_closed {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {c : Nat} {d : Composite} (hc : GoodC cs es c) (hd : cs[c]? = some d) :
    (∀ c' ∈ heldComps d, GoodC cs es c') ∧ ∀ m ∈ d.members.toList, hasVolatile m.type = false := by
  obtain ⟨d', hd', hok⟩ := hc c (.refl c)
  rw [hd] at hd'; cases hd'
  refine ⟨fun c' hc' c'' hr => ?_, shallow_members hok⟩
  obtain ⟨m, hm, hmc⟩ := List.mem_flatMap.1 hc'
  exact hc c'' (.step ⟨d, hd, m, hm, heldComp_of_topComps hmc⟩ hr)

/-- The top-level entries of a `Good` type are `GoodC`. -/
theorem good_topComps {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : QualType} (h : Good cs es t) : ∀ c ∈ topComps t, GoodC cs es c :=
  fun c hc => h.2 c (by rw [← heldComp_ty]; exact heldComp_of_topComps hc)

/-- **An object of a `Good` type has no volatile bit.** -/
theorem noVolTy_good {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : QualType} (h : Good cs es t) : TyNoVol cs t :=
  noVolTy_nil (GoodC cs es) (fun _ _ hc hd => goodC_closed hc hd) h.1 (good_topComps h)

/-! ### The intake -/

open Frontend Frontend.Slice
open SliceCheck (rej_append isEmpty_append reject_ne reject_append_ne foldl_empty foldl_empty' check_functionAt
  checkFunction_paramsAt)

/-- An object type without a volatile part that `checkObjTy` admits, at
either flag, whose structures and unions `checkCompObj` admits, is
`Good`. -/
theorem good_of_checks {es : Array LeanCFrontend.Ast.EnumInfo} {fl : Bool} {cs : Array Composite} {loc loc' : SrcPos} {what what' : String} {q : QualType}
    {al : Nat} (hv : hasVolatile q = false) (h1 : (checkObjTy es loc what q fl).rejections.isEmpty = true)
    (h2 : (checkCompObj cs es loc' what' q al).rejections.isEmpty = true) : Good cs es q := by
  unfold checkObjTy at h1
  cases ho : QualType.object? es q with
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
      simp only at h1
      split at h1
      · -- A pointer of `sliceP?` alone holds no structure or union.
        rename_i hsp
        refine ⟨hv, fun c hc => ?_⟩
        rcases Option.isSome_iff_exists.1 hsp with ⟨τ, hτ⟩
        obtain ⟨t, qs, w⟩ := q
        unfold QualType.sliceP? at hτ
        split at hτ
        · obtain ⟨t', qs', w', he, ht⟩ := Proof.Lower.sliceV_ty hτ
          cases he
          rcases Proof.Lower.ctype_sliceV ht with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨p, τ', rfl, -⟩ <;> cases hc
        · obtain ⟨t', qs', w', he, -, ht⟩ := Proof.Lower.slice_ty hτ
          cases he
          rcases Proof.Lower.ctype_slice ht with ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨p, τ', rfl, -⟩ <;> cases hc
      split at h1
      · simp [reject_ne] at h1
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
`noVolTy_compat` the absent volatile bits. Precisely: `hasVolatile a = false`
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
theorem transfer_closed {es : Array LeanCFrontend.Ast.EnumInfo} {cs₁ cs₀ : Array Composite} {R : Nat → Nat → Bool} {E : EnumCmp}
    (hR : ∀ a b, R a b = true → ∃ c c', cs₁[a]? = some c ∧ cs₀[b]? = some c' ∧ CompMatch R E c c')
    (hinc : ∀ (c : Nat) (e : Composite), cs₁[c]? = some e → e.complete = false → e.members = #[]) :
    ∀ c d, (∃ c', R c c' = true ∧ GoodC cs₀ es c') → cs₁[c]? = some d →
      (∀ c' ∈ heldComps d, ∃ c'', R c' c'' = true ∧ GoodC cs₀ es c'') ∧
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
volatile bit** (`compat_transfer`, `transfer_closed`), given that the
declaring table's incomplete entries list no members (`hinc`):
`CompMatch` compares members only when both entries are complete
(C17 6.2.7p1, 6.7.2.3p4), so an incomplete entry's members are not
constrained by the match. -/
theorem noVolTy_compat {es : Array LeanCFrontend.Ast.EnumInfo} {cs₁ cs₀ : Array Composite} {R : Nat → Nat → Bool} {E : EnumCmp}
    (hR : ∀ a b, R a b = true → ∃ c c', cs₁[a]? = some c ∧ cs₀[b]? = some c' ∧ CompMatch R E c c')
    (hinc : ∀ (c : Nat) (e : Composite), cs₁[c]? = some e → e.complete = false → e.members = #[])
    {a b : QualType} (hq : a.quals.volatile = b.quals.volatile) (ht : tyCompatIn R E a.ty b.ty = true)
    (hb : Good cs₀ es b) : TyNoVol cs₁ a := by
  obtain ⟨h1, h2⟩ := compat_transfer hq ht hb.1
  refine noVolTy_nil (fun c => ∃ c', R c c' = true ∧ GoodC cs₀ es c') (transfer_closed hR hinc) h1 (fun c hc => ?_)
  obtain ⟨c', hc', hr⟩ := h2 c hc
  exact ⟨c', hr, good_topComps hb c' hc'⟩

/-! ### The units that lower -/

open SliceRefs

/-- Each unit of a list that lowers lowers (`SliceFacts.lowerAt_unit`). -/
theorem unit_lowers {am mem : Bool} {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ R ps us bf)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) : ∃ U, lowerKAt ⟨fl, vo, false, am, mem⟩ (R u) P bf = .ok U := by
  rcases hl.getElem? u with ⟨h1, -⟩ | ⟨P', U, h1, -, hl'⟩
  · rw [h1] at hP; cases hP
  · rw [h1] at hP; cases hP; exact ⟨U, hl'⟩

/-- A unit that lowers is in the slice at the flag (`sourceCheckAt`). -/
theorem inSlice_of_lowers {am mem : Bool} {fl vo : Bool} {ps : List Program} {R : Nat → List String} {us : List Lc.Unit} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ R ps us bf)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) : InSliceAt fl P := by
  obtain ⟨U, hU⟩ := unit_lowers hl hP
  obtain ⟨hsrc, -, -⟩ := lowerAt_ok hU
  exact (isEmpty_append.1 (isEmpty_append.1 hsrc).1).1

/-- The structure and union part of `Slice.checkAt fl`. -/
theorem check_compsAt {fl : Bool} {p : Program} (h : InSliceAt fl p) :
    (checkComps p (fun s => (defsOf fl p).refs.toList.contains s) fl).rejections.isEmpty = true := by
  unfold InSliceAt checkAt at h
  simp only [isEmpty_append] at h
  exact h.1.1.1.1.1.2

/-- `WellTyped.global_checked` at the flag `fl`: an object the unit
defines, or declares and uses, passes `checkGlobal` and `compGlobal`. -/
theorem global_checkedAt {fl : Bool} {p : Program} (h : InSliceAt fl p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hc : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true) :
    (checkGlobal p.enums g fl).rejections.isEmpty = true ∧ (compGlobal p.composites p.enums p.functions g).rejections.isEmpty = true := by
  obtain ⟨hd, hdc⟩ := check_parts h
  have hused : (g.status == .declaration) = true → (defsOf fl p).refs.toList.contains g.symbol = true := by
    intro hdecl
    have hu : g.symbol ∈ C.usedSyms p := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · simp [bne, hdecl] at hc
      · exact hc
    exact List.contains_iff_mem.2 (Array.mem_toList_iff.2 (used_refs h _ hu))
  constructor
  · by_cases hdecl : (g.status == .declaration) = true
    · unfold declsOf at hdc
      rw [rej_append, isEmpty_append] at hdc
      have hgs := hdc.1
      have := (foldl_empty _ (fun g => if g.status == .declaration && (defsOf fl p).refs.toList.contains g.symbol
        then (checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g).rejections else #[])
        (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
      have hm : g.symbol ∈ (defsOf fl p).refs := by simpa using hused hdecl
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hdecl, hm]))] at this
      exact (isEmpty_append.1 (by rw [← rej_append]; exact this)).1
    · unfold defsOf at hd
      rw [rej_append, isEmpty_append] at hd
      have hd := hd.1
      unfold defs₀Of at hd
      rw [rej_append, isEmpty_append] at hd
      have hgs := hd.1
      have := (foldl_empty _ (fun g => if g.status == .declaration then #[] else
          (checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g).rejections)
        (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
      simp only [hdecl, Bool.false_eq_true, ↓reduceIte] at this
      exact (isEmpty_append.1 (by rw [← rej_append]; exact this)).1
  · have hcc := check_compsAt h
    unfold checkComps at hcc
    rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
    have hgs := hcc.1.1
    have := (foldl_empty _ (fun g => if g.status != .declaration || (defsOf fl p).refs.toList.contains g.symbol
      then (compGlobal p.composites p.enums p.functions g).rejections else #[]) (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
    have hc' : (g.status != .declaration || (defsOf fl p).refs.toList.contains g.symbol) = true := by
      by_cases hdecl : (g.status == .declaration) = true
      · have hm : g.symbol ∈ (defsOf fl p).refs := by simpa using hused hdecl
        simp [hm]
      · have : (g.status != .declaration) = true := by simpa [bne] using hdecl
        simp [this]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc')] at this
    exact this

/-- **A kept global of a unit in the slice has a `Good` type, or a
volatile part** (`global_checkedAt`, `good_of_checks`; the volatile
objects of the slice, `checkObjTyV`, since c-2c). -/
theorem global_good {fl : Bool} {p : Program} (h : InSliceAt fl p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hc : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true) :
    Good p.composites p.enums g.type ∨ hasVolatile g.type = true := by
  obtain ⟨h1, h2⟩ := global_checkedAt h hg hc
  unfold checkGlobal at h1
  simp only [rej_append, isEmpty_append] at h1
  unfold compGlobal at h2
  rw [rej_append, isEmpty_append] at h2
  have h1 := h1.1.1.1.1.1.1.1
  unfold checkObjTyV at h1
  cases hv : hasVolatile g.type
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h1
    exact .inl (good_of_checks hv h1 h2.1)
  · exact .inr rfl

/-- The checks of a definition's objects in the slice: each parameter's
and local's `checkLocal`, `compFunction`'s `checkCompObj` of each, and
its refusal of an automatic object with a volatile part and no
initialiser (R4, the third volatile flip). -/
theorem def_vars_checks {fl : Bool} {P : Program} (hc : InSliceAt fl P) {d : FunctionDecl} {b : FunctionBody}
    (hd : d ∈ P.functions.toList) (hb : d.body = some b) :
    (∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList,
      (checkLocal P.enums d.name v fl).rejections.isEmpty = true ∧
      (checkCompObj P.composites P.enums v.loc s!"'{v.name}' in '{d.name}'" v.type v.align).rejections.isEmpty = true) ∧
    ∀ v ∈ b.locals.toList, hasVolatile v.type = true → v.name ∈ stmtInits b.body := by
  have hcf := check_functionAt hc hd (by simp [hb])
  have hps := checkFunction_paramsAt hb hcf
  have hls : ∀ v ∈ b.locals.toList, (checkLocal P.enums d.name v fl).rejections.isEmpty = true := by
    simp only [checkFunction, hb, rej_append, isEmpty_append] at hcf
    obtain ⟨-, ⟨⟨⟨⟨-, -⟩, hls⟩, -⟩, -⟩⟩ := hcf
    rw [← Array.foldl_toList] at hls
    exact (foldl_empty _ (fun v => (checkLocal P.enums d.name v fl).rejections) (fun acc v => rfl) _ _ hls).2
  have hcc := check_compsAt hc
  unfold checkComps at hcc
  rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
  have hfs := hcc.1.2
  have hcomp := (foldl_empty _ (fun f => (compFunction P.composites P.enums P.functions f fl).rejections)
    (fun acc f => rej_append _ _) _ _ hfs).2 d hd
  unfold compFunction at hcomp
  simp only [hb, rej_append, isEmpty_append] at hcomp
  obtain ⟨⟨⟨hvo, -⟩, hr4⟩, -⟩ := hcomp
  have hvo := (foldl_empty _ (fun v : LocalVar => (checkCompObj P.composites P.enums v.loc
      s!"'{v.name}' in '{d.name}'" v.type v.align).rejections) (fun acc v => rej_append _ _) _ _ hvo).2
  rw [← Array.foldl_toList] at hr4
  have hr4 := (foldl_empty _ (fun v : LocalVar =>
      (if hasVolatile v.type && !(stmtInits b.body).contains v.name then
        reject "slice.volatile" v.loc
          s!"'{if v.source.isEmpty then v.name else v.source}' in '{d.name}' is an automatic object with a volatile part and no initialiser, outside the slice"
       else ok).rejections)
    (fun acc v => by split <;> simp [rej_append, ok]) _ _ hr4).2
  refine ⟨fun v hv => ⟨?_, hvo v hv⟩, fun v hv hvv => ?_⟩
  · rcases List.mem_append.1 hv with h | h
    · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h
      exact (hps pa hpa).1
    · exact hls v h
  · have := hr4 v hv
    by_cases hn : v.name ∈ stmtInits b.body
    · exact hn
    · simp [hvv, hn, reject] at this

/-- **The parameters and locals of a definition of a unit in the slice**
have `Good` types, or are automatic volatile objects of the slice
(`Slice.autoVolTy`, the third volatile flip) (`checkLocal`, and
`compFunction`'s `checkCompObj`). -/
theorem def_vars_good {fl : Bool} {P : Program} (hc : InSliceAt fl P) {d : FunctionDecl} {b : FunctionBody}
    (hd : d ∈ P.functions.toList) (hb : d.body = some b) :
    ∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList,
      (hasVolatile v.type = false → Good P.composites P.enums v.type) ∧
        (hasVolatile v.type = true → autoVolTy v.type = true) := by
  intro v hv
  obtain ⟨hloc, hvo⟩ := (def_vars_checks hc hd hb).1 v hv
  exact ⟨fun hnv => good_of_checks hnv (SliceCheck.checkLocal_noVol hloc hnv) hvo,
    SliceCheck.checkLocal_autoVol hloc⟩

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
defines, or declares and uses, or retains (`Linked.retained`)
(`unitSyms`, from which `Linked.syms` comes; not a function's,
`Linked.WF.oneKind`). -/
theorem kept_decl {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms)
    (hne : L.objDecls s ≠ []) :
    ∃ d₀ ∈ L.objDecls s, ∃ P, L.units[d₀.1]? = some P ∧ d₀.2 ∈ P.globals.toList ∧
      ((d₀.2.status != .declaration || (usedSyms P).contains d₀.2.symbol) = true ∨
        (L.retained d₀.1).contains d₀.2.symbol = true) := by
  have hs' := hs
  unfold Linked.syms at hs'
  rw [Progress.mem_dedup] at hs'
  obtain ⟨⟨P, u⟩, hpu, hsu⟩ := List.mem_flatMap.1 hs'
  have hP : L.units[u]? = some P := List.mk_mem_zipIdx_iff_getElem?.1 hpu
  unfold unitSyms at hsu
  rcases List.mem_append.1 hsu with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    obtain ⟨hgm, hk⟩ := List.mem_filter.1 hg
    rw [Bool.or_eq_true] at hk
    exact ⟨(u, g), mem_objDecls hP hgm, P, hP, hgm, hk⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    have hfm := (List.mem_filter.1 hf).1
    rcases hwf.oneKind _ hs with h0 | h0
    · exact absurd h0 hne
    · have := mem_funDecls hP hfm
      rw [h0] at this; cases this

end VolFree

/-- **The facts of the retained declarations** (`C.Linked.retained`):
each global a unit retains has a `Good` type, or a volatile part and a
size, as `Admit.globals` and `Linked.WF.objTypes` give a kept one. It
ranges over every entry of a unit's globals whose symbol the unit
retains. For a definition or a used declaration, the intake's ordinary
checks give these facts. For a declaration kept solely by retention,
neither the intake's `Good` facts nor `WF.objTypes`' size check apply,
so the facts are taken: the commons rewrite retains the declarations
its common definitions become (docs/design/COMMONS.md, section 3).
Carrying the original definitions' facts to every retained entry of the
symbol relies on a unit having one entry per symbol
(`Names.check`). -/
def RetainedOK (L : C.Linked) : Prop :=
  ∀ (u : Nat) P, L.units[u]? = some P → ∀ g ∈ P.globals.toList, (L.retained u).contains g.symbol = true →
    (WellTyped.Good P.composites P.enums g.type ∨ C.hasVolatile g.type = true) ∧
      (C.hasVolatile g.type = true → ∃ n, C.objSize L.target (L.comps u) (L.enums u) g.type.ty = some n)

/-- **The retained declarations have `Good` types**: `Good` supplies
`RetainedOK`'s first disjunct for each and makes its premise about a
volatile part's size vacuous (`RetainedGood.ok`). A retained declaration
of an incomplete structure type, which C17 6.2.5p22 permits, is not
`Good`, volatile part or not. -/
def RetainedGood (L : C.Linked) : Prop :=
  ∀ (u : Nat) P, L.units[u]? = some P → ∀ g ∈ P.globals.toList, (L.retained u).contains g.symbol = true →
    WellTyped.Good P.composites P.enums g.type

/-- A link that retains nothing has `RetainedGood`. -/
theorem RetainedGood.of_nil {L : C.Linked} (hr : L.retained = fun _ => []) : RetainedGood L := by
  intro u P _ g _ hc
  rw [hr] at hc; cases hc

/-- `Good` types are `RetainedOK`'s first case, with no volatile part. -/
theorem RetainedGood.ok {L : C.Linked} (h : RetainedGood L) : RetainedOK L := by
  intro u P hP g hg hc
  have hgood := h u P hP g hg hc
  refine ⟨.inl hgood, fun hv => ?_⟩
  rw [hgood.1] at hv; cases hv

/-- A link that retains nothing has `RetainedOK`. -/
theorem RetainedOK.of_nil {L : C.Linked} (hr : L.retained = fun _ => []) : RetainedOK L :=
  (RetainedGood.of_nil hr).ok

/-- **The check's automatic volatile objects are `AutoVolTy`**: a
volatile object of the slice (`Slice.volObjTy`) with no `const` at any
array level (`C.arrayQuals`) and volatile innermost elements
(`Slice.leafQuals`). -/
theorem autoVolTy_of_check : ∀ {q : QualType}, Frontend.Slice.volObjTy q = true → (C.arrayQuals q).const = false →
    (Frontend.Slice.leafQuals q).volatile = true → AutoVolTy q
  | .mk (.array e (.fixed n)) qs w, h, hc, hl => by
    simp only [Frontend.Slice.volObjTy, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [C.arrayQuals, Quals.union, Bool.or_eq_false_iff] at hc
    exact ⟨hc.2, h.1.1, h.1.2, autoVolTy_of_check h.2 hc.1 (by simpa [Frontend.Slice.leafQuals] using hl)⟩
  | .mk (.int k) qs w, h, hc, hl => by
    simp only [Frontend.Slice.volObjTy, Bool.and_eq_true] at h
    simp only [C.arrayQuals] at hc
    simp only [Frontend.Slice.leafQuals] at hl
    exact ⟨hl, hc, h.1.1, h.1.2, fun hk => by subst hk; exact absurd h.2 (by decide)⟩
  | .mk (.array _ .incomplete) _ _, h, _, _ | .mk (.array _ (.variable _)) _ _, h, _, _
  | .mk (.array _ .unspecified) _ _, h, _, _
  | .mk .void _ _, h, _, _ | .mk (.enum _) _ _, h, _, _ | .mk (.float _) _ _, h, _, _
  | .mk (.complex _) _ _, h, _, _
  | .mk (.function _) _ _, h, _, _ | .mk (.composite _) _ _, h, _, _ | .mk .nullptr _ _, h, _, _
  | .mk (.pointer _) _ _, h, _, _ | .mk (.atomic ..) _ _, h, _, _ => by simp [Frontend.Slice.volObjTy] at h

theorem autoVolTy_of_bool {q : QualType} (h : Frontend.Slice.autoVolTy q = true) : AutoVolTy q := by
  simp only [Frontend.Slice.autoVolTy, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact autoVolTy_of_check h.1.1 h.1.2 h.2

open VolFree in
/-- **The objects of the definitions of units that lower with no volatile
part have no volatile bit**: their types are `Good` (`def_vars_good`,
from `Slice.checkLocal` and `Slice.compFunction`), so `noVolTy_good`. -/
theorem objsNoVol_of_lower {am mem : Bool} {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
    (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us bf) :
    ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
      ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList, C.hasVolatile v.type = false →
        C.TyNoVol ((srcL ps).comps u) v.type := by
  intro u sym d body hd v hv hnv
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
  rw [CStep.comps_of_unit hP]
  exact noVolTy_good ((def_vars_good (inSlice_of_lowers hl hP) hmem hb v hv).1 hnv)

/-- A type with an array view is no `sliceAt?` type at either flag. -/
theorem sliceAt_array {es : Array EnumInfo} {vo : Bool} {e : QualType} {n : ArrayLen} {q : Quals} {w : Option String} :
    Frontend.Slice.QualType.sliceAt? es vo (.mk (.array e n) q w) = none := by
  cases vo <;> simp [Frontend.Slice.QualType.sliceAt?, Frontend.Slice.QualType.sliceV?, Frontend.Slice.QualType.slice?,
    Frontend.Slice.CType.sliceV?, Frontend.Slice.CType.slice?]

/-- **The objects of the definitions of units that lower** have no
volatile bit or are automatic volatile objects (`ObjsVolOK.objs`): the
first with no volatile part (`objsNoVol_of_lower`), the second with one
(`def_vars_good`, `autoVolTy_of_bool`). -/
theorem objsVolOK_objs_of_lower {am mem : Bool} {fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
    (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us bf) :
    ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
      ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList,
        C.TyNoVol ((srcL ps).comps u) v.type ∨ AutoVolTy v.type := by
  intro u sym d body hd v hv
  cases hnv : C.hasVolatile v.type
  · exact .inl (objsNoVol_of_lower hl u sym d body hd v hv hnv)
  · obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
    obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL ps) hP hd
    exact .inr (autoVolTy_of_bool ((VolFree.def_vars_good (VolFree.inSlice_of_lowers hl hP) hmem hb v hv).2 hnv))

end VerifiedCC.Proof.Lower
