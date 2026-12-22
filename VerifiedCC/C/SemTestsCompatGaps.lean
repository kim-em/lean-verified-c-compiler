/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
import VerifiedCC.C.SemTestsSmallGaps

/-!
# Regression tests of the C semantics: the last gaps of type compatibility

`tyCompatIn`, `qtCompatIn`, `funCompatIn` and `CompMatch` follow C17
6.2.7p1 in the three places where they used to be stricter
(docs/C-SEMANTICS.md, *Type compatibility*). Each case was undefined, or
did not link, before; each has the incompatible case beside it, which
stays so. `scripts/mutation-check.sh` checks that each rejects its
mutation (docs/design/MUTATIONS.md, *The last gaps of type
compatibility*).

* An enumerated type is compatible with its compatible integer type
  (6.7.2.2p4), read in its own unit's table, in either order and within
  one unit; not with another integer type, nor when the entry is
  incomplete (`compat_enum_int`); also behind a pointer
  (`compat_enum_ptr`).
* The default argument promotions change an enumerated parameter as its
  compatible type: `int f(enum e)` is compatible with `int f()` when
  `e`'s compatible type is `unsigned int`, not when it is `unsigned
  char` (GCC's `packed`), atomic or not (`compat_enum_promo`).
* A call of the environment's `void take(enum e)` through `void
  (*)(unsigned)`, `((void (*)(unsigned))take)(7u)`, is checked against
  the definition (`ExtCallOK`; `ext_call_enum_as_uint`); through `void
  (*)(int)`, not (`ext_call_enum_as_int`).
* A call of `void cb(enum E, struct S *)`, whose `struct S` has an `enum
  E x` member, from another unit through `void (*)(unsigned, struct S
  *)` with its own `struct S { unsigned x; }` (the type premises of
  `CallStep.internal`, a compatibility test only;
  `callback_struct_enum_member`); not with `struct S { int x;
  }` (`callback_struct_int_member`).
* The alignment of an aligned typedef is no qualifier: `AI *` and `int
  *` for `typedef int AI __attribute__((aligned(8)))` are compatible,
  `AI *` and `const int *` not (`compat_aligned_typedef`), also as a
  structure member's type (`compat_aligned_member`) and at the top level
  of an object's declarations: the definition `AI g;` links with a
  declaration of `g` as `int` (`aligned_typedef_links`), not as `const
  int` (`aligned_typedef_const_unlinkable`).
* A structure ending in a flexible array member is compatible with the
  same ending in `char data[1]` when their layouts agree
  (`compat_flexible`); `struct { char tag; char data[]; }` has size 1
  and the other size 2, so these do not (a requirement of the model,
  `compat_flexible_layout`).
-/

namespace VerifiedCC.C.SemTestsCompatGaps

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy fd)
open VerifiedCC.C.SemTestsSmallGaps (enumAB enumPacked enumFwd)

def uintTy : QualType := .mk (.int .uint) {} none
def voidTy : QualType := .mk .void {} none
def ptrTo (t : CType) (q : Quals := {}) : CType := .pointer (.mk t q none)

def P : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

/-- Not compatible: no relation of composite entries makes them so. -/
theorem not_compatIn {L : Linked} {u u' : Nat} {t t' : CType} (h : ∀ R, tyCompatIn R (L.enumRel u u') t t' = false) :
    ¬ L.CompatTy u u' t t' := by
  rintro ⟨R, -, -, hR⟩
  have h' : tyCompatIn R (L.enumRel u u') t t' = true := hR
  rw [h R] at h'
  cases h'

/-! ### An enumerated type and its compatible integer type -/

/-- Unit 0: `enum e { A, B }` (compatible type `unsigned int`), a GNU
forward reference `enum e;` (incomplete), and `enum e` packed (`unsigned
char`). Unit 1 has no enumerated types. -/
def LEI : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with enums := #[enumAB, enumFwd, enumPacked] }, P] }

/-- `enum e` is compatible with `unsigned int` (C17 6.7.2.2p4: GCC's
choice), in either order, across units and within one; not with `int`;
an incomplete `enum e` with neither; the packed one with `unsigned
char`. -/
theorem compat_enum_int :
    LEI.CompatTy 0 1 (.enum 0) (.int .uint) ∧ LEI.CompatTy 1 0 (.int .uint) (.enum 0) ∧
      LEI.CompatTy 0 0 (.enum 0) (.int .uint) ∧ LEI.CompatTy 0 0 (.int .uint) (.enum 0) ∧
      LEI.CompatTy 0 1 (.enum 2) (.int .uchar) ∧
      ¬ LEI.CompatTy 0 1 (.enum 0) (.int .int) ∧ ¬ LEI.CompatTy 1 0 (.int .int) (.enum 0) ∧
      ¬ LEI.CompatTy 0 1 (.enum 1) (.int .uint) ∧ ¬ LEI.CompatTy 0 1 (.enum 2) (.int .uint) := by
  refine ⟨Linked.compatTy_none (by decide +kernel), Linked.compatTy_none (by decide +kernel),
    Linked.compatTy_none (by decide +kernel), Linked.compatTy_none (by decide +kernel),
    Linked.compatTy_none (by decide +kernel), not_compatIn (fun _ => rfl), not_compatIn (fun _ => rfl),
    not_compatIn (fun _ => rfl), not_compatIn (fun _ => rfl)⟩

/-- Behind a pointer too: `enum e *` and `unsigned *` (6.7.6.1p2), not
`enum e *` and `int *`, nor `enum e *` and `const unsigned *`. -/
theorem compat_enum_ptr :
    LEI.CompatTy 0 1 (ptrTo (.enum 0)) (ptrTo (.int .uint)) ∧ ¬ LEI.CompatTy 0 1 (ptrTo (.enum 0)) (ptrTo (.int .int)) ∧
      ¬ LEI.CompatTy 0 1 (ptrTo (.enum 0)) (ptrTo (.int .uint) { const := true }) :=
  ⟨Linked.compatTy_none (by decide +kernel), not_compatIn (fun _ => rfl), not_compatIn (fun _ => rfl)⟩

/-- `int (enum e)` and `int ()`: a parameter of enumerated type is
changed by the default argument promotions as its compatible type is
(`promoChangesIn`; 6.7.6.3p15, 6.3.1.1p2): `enum e` (`unsigned int`) is
not, so the types are compatible, also with `_Atomic(enum e)` (GCC's
reading, as for `_Atomic int`) and with the prototype on the right; the
packed one (`unsigned char`, promoted to `int`) is, and so is an
incomplete one, whose compatible type is not known. -/
theorem compat_enum_promo :
    funCompatIn (fun _ _ => false) (LEI.enumRel 0 1) (.mk intTy [.mk (.enum 0) {} none] false true) (.mk intTy [] false false) = true ∧
      funCompatIn (fun _ _ => false) (LEI.enumRel 1 0) (.mk intTy [] false false) (.mk intTy [.mk (.enum 0) {} none] false true) = true ∧
      funCompatIn (fun _ _ => false) (LEI.enumRel 0 1)
        (.mk intTy [.mk (.atomic (.enum 0) 4 4) {} none] false true) (.mk intTy [] false false) = true ∧
      funCompatIn (fun _ _ => false) (LEI.enumRel 0 1) (.mk intTy [.mk (.enum 2) {} none] false true) (.mk intTy [] false false) = false ∧
      funCompatIn (fun _ _ => false) (LEI.enumRel 0 1) (.mk intTy [.mk (.enum 1) {} none] false true) (.mk intTy [] false false) = false := by
  decide +kernel

/-! ### `((void (*)(unsigned))take)(7u)` for the environment's `void take(enum e)` -/

def takeTy : FunType := .mk voidTy [.mk (.enum 0) {} none] false true
def uintFn : FunType := .mk voidTy [uintTy] false true
def intFn : FunType := .mk voidTy [intTy] false true

def takeDecl : FunctionDecl := { fd "take" .external .none none with type := takeTy }

/-- One unit: `enum e { A, B }` and the declaration `void take(enum e);`. -/
def LT : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with enums := #[enumAB], functions := #[takeDecl] }] }

theorem lt_decls : LT.funDecls ⟨none, "take"⟩ = [(0, takeDecl)] := rfl

/-- **The call is checked against the definition** `void take(enum e)`
(home unit 0): the declaration is compatible with it (6.2.7p2), and so
is the call's type `void (unsigned)` (6.5.2.2p9, 6.7.2.2p4), whose
`unsigned` argument agrees with the `enum e` parameter (6.5.2.2p6). So
`Step.callUB` does not apply. -/
theorem ext_call_enum_as_uint :
    ExtCallOK LT EnvSpec.any Mem.empty 0 "take" uintFn [.int .uint] [.int 7] 0 takeTy false := by
  refine ⟨⟨by decide, rfl, by decide +kernel, fun h' t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => by simp [Mem.empty] at hd, Linked.compatTy_none (by decide +kernel),
    fun _ => .cons (.inl (Linked.compatTy_none (by decide +kernel))) .nil⟩
  rw [lt_decls] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  exact Linked.compatTy_none (by decide +kernel)

/-- **Through `void (*)(int)`, not**: `int` is not `enum e`'s compatible
type, so no definition the declaration allows is compatible with the
call's type. -/
theorem ext_call_enum_as_int :
    ¬ ExtTypeOK LT 0 0 intFn [.int .int] [.int 7] takeTy false :=
  fun ⟨hc, _⟩ => not_compatIn (fun _ => rfl) hc

/-! ### A callback with an enumerated member in one unit, `unsigned` in another -/

/-- `struct S { t x; }`. -/
def compS (t : CType) : Composite :=
  { tag := some "S", isUnion := false, members := #[{ name := some "x", type := .mk t {} none, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `void (enum E, struct S *)` in unit 1, whose `struct S` has an `enum
E x` member (`E`: `enumAB`, compatible type `unsigned int`); `void
(unsigned, struct S *)` in unit 0, whose `struct S` has `unsigned x`; in
unit 2, `int x`. -/
def cbTy : FunType := .mk voidTy [.mk (.enum 0) {} none, .mk (ptrTo (.composite 0)) {} none] false true
def callTy : FunType := .mk voidTy [uintTy, .mk (ptrTo (.composite 0)) {} none] false true

def LCB : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[compS (.int .uint)] },
    { P with composites := #[compS (.enum 0)], enums := #[enumAB] }, { P with composites := #[compS (.int .int)] }] }

/-- The relation of entry 0 of two units' tables. -/
def r00 : Nat → Nat → Bool := fun a b => a == 0 && b == 0

/-- Entry 0 of unit `u`'s table and of unit 1's are compatible, by `r00`. -/
theorem lcb_compat {u : Nat} (hu : u ≠ 1) (h : CompMatch r00 (LCB.enumRel u 1) (LCB.comps u)[0]! (LCB.comps 1)[0]!)
    (hu0 : (LCB.comps u)[0]? = some (LCB.comps u)[0]!) {t t' : CType} (hc : tyCompatIn r00 (LCB.enumRel u 1) t t' = true) :
    LCB.CompatTy u 1 t t' :=
  ⟨r00, fun a b hr => by
      simp only [r00, Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
      exact ⟨_, _, hu0, rfl, h⟩,
    fun e => absurd e hu, hc⟩

/-- **The call is checked as C17 asks**: the premises of
`CallStep.internal` that compare types hold. A compatibility test only:
the by-value `enum E` parameter still has no binding (`BindParams`, as
enumerated objects have no rules yet, *Small constructs*), so the call
takes no step until the follow-up that gives them rules. The
definition's type `void (enum E, struct S *)` is compatible with the
call's `void (unsigned, struct S *)` (6.5.2.2p9), the two `struct S`
being compatible member by member (6.2.7p1: `enum E x` and `unsigned x`,
6.7.2.2p4), and the arguments agree with the parameters (6.5.2.2p6). -/
theorem callback_struct_enum_member :
    LCB.CompatTy 1 0 (.function cbTy) (.function callTy) ∧
      ArgsOK T (LCB.CompatTy 0 1) false false [.int .uint, ptrTo (.composite 0)] (cbTy.params.map (·.ty))
        [.int 7, .ptr (.addr 0)] := by
  have hm : CompMatch r00 (LCB.enumRel 0 1) (compS (.int .uint)) (compS (.enum 0)) :=
    ⟨rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩
  have h01 : ∀ t t', tyCompatIn r00 (LCB.enumRel 0 1) t t' = true → LCB.CompatTy 0 1 t t' :=
    fun _ _ hc => lcb_compat (by decide) hm rfl hc
  refine ⟨⟨fun a b => a == 0 && b == 0, fun a b hr => ?_, fun h => absurd h (by decide), by decide +kernel⟩,
    .cons (.inl (Linked.compatTy_none (by decide +kernel))) (.cons (.inl (h01 _ _ (by decide +kernel))) .nil)⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hr; obtain ⟨rfl, rfl⟩ := hr
  exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩

/-- **Not with `struct S { int x; }`**: `enum E` (compatible type
`unsigned int`) and `int` are not compatible, so neither are the two
`struct S`, and the call's type is not the definition's. -/
theorem callback_struct_int_member :
    ¬ LCB.CompatTy 1 2 (.function cbTy) (.function (.mk voidTy [uintTy, .mk (ptrTo (.composite 0)) {} none] false true)) := by
  rintro ⟨R, hR, -, h⟩
  cases hr : R 0 0
  · simp [tyCompatIn, funCompatIn, paramsCompatIn, qtCompatIn, cbTy, ptrTo, uintTy, voidTy, hr] at h
  obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 hr
  have e1 : (LCB.comps 1)[0]? = some (compS (.enum 0)) := rfl
  have e2 : (LCB.comps 2)[0]? = some (compS (.int .int)) := rfl
  rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
  have := (hm rfl).2.2
  change _ ∧ _ at this
  have hx : tyCompatIn R (LCB.enumRel 1 2) (.enum 0) (.int .int) = false := rfl
  simp [compS, memberMatch, qtCompatIn, hx] at this

/-! ### Aligned typedefs -/

/-- `AI`, for `typedef int AI __attribute__((aligned(8)))`. -/
def aiTy : QualType := .mk (.int .int) { align := 8 } (some "AI")

/-- `AI *` and `int *` are compatible (the alignment is no qualifier,
`Quals.cvr`), across units and within one; `AI *` and `const int *` are
not (6.7.3p10), nor `AI *` and `long *`. -/
theorem compat_aligned_typedef :
    LEI.CompatTy 0 1 (.pointer aiTy) (ptrTo (.int .int)) ∧ LEI.CompatTy 0 0 (ptrTo (.int .int)) (.pointer aiTy) ∧
      ¬ LEI.CompatTy 0 1 (.pointer aiTy) (ptrTo (.int .int) { const := true }) ∧
      ¬ LEI.CompatTy 0 1 (.pointer aiTy) (ptrTo (.int .long)) :=
  ⟨Linked.compatTy_none (by decide), Linked.compatTy_none (by decide), not_compatIn (fun _ => rfl),
    not_compatIn (fun _ => rfl)⟩

/-- `AI g;` (a tentative definition, aligned to 8) in unit 0, a
declaration of `g` as `int` in unit 1 (aligned to 4, which divides 8),
and as `const int` in unit 2. -/
def gAI : GlobalVar := { SemTests.gv "g" .external .tentative with type := aiTy, align := 8 }
def gInt (q : Quals) : GlobalVar := { SemTests.gv "g" .external .declaration with type := .mk (.int .int) q none }

def LG : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with globals := #[gAI] }, { P with globals := #[gInt {}] }] }
def LGc : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with globals := #[gAI] }, { P with globals := #[gInt { const := true }] }] }

/-- **`AI g;` and a declaration of `g` as `int` link** (`Linked.WF.sameObjType`
compares the C qualifiers, `Quals.cvr`; `alignDef` the alignments), as
GCC has them. -/
theorem aligned_typedef_links : LG.WF := by
  have hs : LG.syms = [⟨none, "g"⟩] := by decide
  have ho : LG.objDecls ⟨none, "g"⟩ = [(0, gAI), (1, gInt {})] := rfl
  have hod : LG.objDefs ⟨none, "g"⟩ = [(0, gAI)] := rfl
  have hf : LG.funDecls ⟨none, "g"⟩ = [] := rfl
  have hfd : LG.funDefs ⟨none, "g"⟩ = [] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?tlsNoRef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  -- `tlsNoRef`: neither unit has an initialiser.
  case tlsNoRef =>
    intro u P hP g hg i hi
    rcases u with _ | _ | u <;> simp only [LG, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP <;> subst hP <;>
      simp only [List.mem_singleton] at hg <;> subst hg <;>
      simp [gAI, gInt, SemTests.gv] at hi
  · intro P hP; simp only [LG, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> rfl
  all_goals intro s hs'; rw [hs, List.mem_singleton] at hs'; subst hs'
  all_goals simp only [ho, hod, hf, hfd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, false_implies, implies_true, List.length_nil, List.length_cons]
  all_goals first | (exact .inl (by decide)) | (intro _ _ _ he _; exact absurd he (VerifiedCC.C.incElemSize_ne_some (by decide))) | (intro _ he; exact absurd he (VerifiedCC.C.not_incElem (by decide))) | (intro _ _; decide) | decide | trivial |
    exact ⟨⟨⟨trivial, Linked.compatTy_none (by decide)⟩, rfl, Linked.compatTy_none (by decide)⟩,
      ⟨rfl, Linked.compatTy_none (by decide)⟩, trivial, Linked.compatTy_none (by decide)⟩ |
    exact ⟨fun _ => rfl, fun _ => rfl⟩ |
    (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro n n' h h' <;> exact Option.some.inj (h.symm.trans h')) |
    (intro h; exact absurd h (by decide)) |
    (intro n hn; exact ⟨List.replicate n (.int 0), by simp [initBytes, gAI, SemTests.gv]⟩) |
    (intro i hi; simp [gAI, SemTests.gv] at hi) |
    (intro i sym off hm; simp_all [gAI, SemTests.gv]) |
    ((repeat' (first | apply And.intro | intro _)) <;> first | exact .inl (by decide) | exact absurd ‹VerifiedCC.C.incElemSize _ _ _ = some _› (VerifiedCC.C.incElemSize_ne_some (by decide)) | exact absurd ‹(VerifiedCC.C.incElemSize _ _ _).isSome = true› (VerifiedCC.C.not_incElem (by decide)) | decide)

/-- **`AI g;` and a declaration of `g` as `const int` do not**: `const` is a
qualifier (6.7.3p10). -/
theorem aligned_typedef_const_unlinkable : ¬ LGc.WF := by
  intro hwf
  have hs : (⟨none, "g"⟩ : Sym) ∈ LGc.syms := by decide
  have ho : LGc.objDecls ⟨none, "g"⟩ = [(0, gAI), (1, gInt { const := true })] := rfl
  have := (hwf.sameObjType _ hs (0, gAI) (by rw [ho]; simp) (1, gInt { const := true }) (by rw [ho]; simp)).1
  exact absurd this (by decide)

/-- `struct A { AI x; long y; }` (`al = 8`) and `struct A { int x; long
y; }` (`al = 0`): one layout (size 16, alignment 8). -/
def compA (al : Nat) : Composite :=
  { tag := some "A", isUnion := false,
    members := #[{ name := some "x", type := .mk (.int .int) { align := al } none, offset := 0, align := 8 },
      { name := some "y", type := .mk (.int .long) {} none, offset := 8, align := 8 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }

/-- The two `struct A` match (`CompMatch`): the member types `AI` and
`int` are compatible. -/
theorem compat_aligned_member :
    CompMatch (fun _ _ => false) (LEI.enumRel 0 1) (compA 8) (compA 0) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩

/-! ### Flexible array members -/

/-- `struct F { long n; char tag; char data[]; }` (`flex`), or with
`char data[1]`: one layout (size 16, alignment 8). -/
def compF (flex : Bool) : Composite :=
  { tag := some "F", isUnion := false,
    members := #[{ name := some "n", type := .mk (.int .long) {} none, offset := 0, align := 8 },
      { name := some "tag", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "data", type := .mk (.array (.mk (.int .char) {} none) (if flex then .incomplete else .fixed 1)) {} none,
        offset := 9, align := 1 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := flex, packed := false }

/-- `struct G { char tag; char data[]; }` (size 1), or with `char
data[1]` (size 2). -/
def compG (flex : Bool) : Composite :=
  { tag := some "G", isUnion := false,
    members := #[{ name := some "tag", type := .mk (.int .char) {} none, offset := 0, align := 1 },
      { name := some "data", type := .mk (.array (.mk (.int .char) {} none) (if flex then .incomplete else .fixed 1)) {} none,
        offset := 1, align := 1 }],
    size := if flex then 1 else 2, align := 1, complete := true, hasFlexibleArray := flex, packed := false }

/-- **Compatible** (6.2.7p1, 6.7.6.2p6: `char []` and `char [1]`), the
flexible-array flag taking no part. -/
theorem compat_flexible :
    CompMatch (fun _ _ => false) (LEI.enumRel 0 1) (compF true) (compF false) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide +kernel⟩⟩

/-- **Not of another layout**: the model asks compatible structures for
one size, which 6.2.7p1 does not (docs/C-SEMANTICS.md, *Type
compatibility*). -/
theorem compat_flexible_layout (R : Nat → Nat → Bool) :
    ¬ CompMatch R (LEI.enumRel 0 1) (compG true) (compG false) :=
  fun ⟨_, _, h⟩ => absurd (h rfl).1 (by decide)

end VerifiedCC.C.SemTestsCompatGaps
