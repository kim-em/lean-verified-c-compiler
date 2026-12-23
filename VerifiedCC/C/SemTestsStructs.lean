/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: structures and unions

Milestone 4, structures and unions (docs/C-SEMANTICS.md, *Structures and
unions*). Like `SemTests.lean`, these import only the definitions and
`scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *Milestone 4, structures and unions*):

* layout from the table: `struct_layout` (`compSize`, `objSize`,
  `objAlign`, `memberOf`), `incomplete_no_size` (`compSize`);
* initialisers: `struct_subobject` (`subobject` through elements and
  members), `bitfield_no_subobject` (no subobject at a bit-field);
* member access: `member_offset` (`Red.member`), `member_beyond_ub` (the
  member must lie within the object), `member_one_past_ub` (the base
  must designate a whole structure: not one past an array of them),
  `member_amb_ok`, `member_amb_sub_ub` and `amb_sub_ok` (an ambiguous base
  is committed by the structure's size, also for the member at offset 0),
  `member_outside_struct_ub` (a member starts within its structure),
  `member_fam_at_size` (or at its end, for a flexible array member),
  `member_needs_lvalue` (`NodeInSlice`);
* byte semantics: `member_store_keeps_padding` (a member store changes
  only the member's bytes), `union_pun_low_byte` (a union's byte member
  reads the low byte of an `int` stored through another member),
  `union_init_zeroes` (initialising a union first zeroes all its bytes);
* compatibility across units: `compat_same_unit_by_entry` (entries of
  one unit are distinct types; of two units, compared member by member),
  `compat_members_deep` (the members' types compared through the tables).

The structure is `struct pt { char c; int x; long y; }` (16 bytes,
aligned to 8; `c` at 0, `x` at 4, `y` at 8) at entry 0 of the table,
with an incomplete structure at entry 1 and
`struct bf { int a : 3; int b; }` at entry 2, and
`union u { int i; char c; }` at entry 3.
-/

namespace VerifiedCC.C.SemTestsStructs

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy blk0 mem1)

def charTy : QualType := .mk (.int .char) {} none
def longTy : QualType := .mk (.int .long) {} none

def ptComp : Composite :=
  { tag := some "pt", isUnion := false,
    members := #[{ name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "x", type := intTy, offset := 4, align := 4 },
      { name := some "y", type := longTy, offset := 8, align := 8 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def fwdComp : Composite :=
  { tag := some "fwd", isUnion := false, members := #[], size := 0, align := 1, complete := false,
    hasFlexibleArray := false, packed := false }

def bf3 : Option BitFieldLayout := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, «signed» := true }

def bfComp : Composite :=
  { tag := some "bf", isUnion := false,
    members := #[{ name := some "a", type := intTy, offset := 0, bitField := bf3, align := 4 },
      { name := some "b", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def uComp : Composite :=
  { tag := some "u", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "c", type := charTy, offset := 0, align := 1 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def cs : Array Composite := #[ptComp, fwdComp, bfComp, uComp]

def ptTy : QualType := .mk (.composite 0) {} none
def ptArrTy : QualType := .mk (.array ptTy (.fixed 3)) {} none
def bfTy : QualType := .mk (.composite 2) {} none

/-! ### Layout -/

/-- `struct pt` has 16 bytes, alignment 8; `struct pt[3]` has 48; its
member `y` is at offset 8. -/
theorem struct_layout : objSize T cs #[] ptTy.ty = some 16 ∧ objAlign T cs #[] ptTy.ty = some 8 ∧
    objSize T cs #[] ptArrTy.ty = some 48 ∧ objAlign T cs #[] ptArrTy.ty = some 8 ∧
    (memberOf cs 0 2).map (·.offset) = some 8 ∧ memberOf cs 0 3 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An incomplete structure has no size, so no object of it. -/
theorem incomplete_no_size : compSize cs 1 = none ∧ objSize T cs #[] (.composite 1) = none := ⟨rfl, rfl⟩

/-! ### Subobjects of initialisers -/

/-- `ptArr[2].x` is at `2 * 16 + 4`; `ptArr[1].y` at `16 + 8`; there is
no `ptArr[3].x`, and no member 3. -/
theorem struct_subobject : subobject T cs #[] ptArrTy [.element 2, .member 0 1] = some (36, intTy) ∧
    subobject T cs #[] ptArrTy [.element 1, .member 0 2] = some (24, longTy) ∧
    subobject T cs #[] ptArrTy [.element 3, .member 0 1] = none ∧
    subobject T cs #[] ptTy [.member 0 3] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A bit-field is not a subobject that an initialiser step stores into;
the next member is. -/
theorem bitfield_no_subobject : subobject T cs #[] bfTy [.member 2 0] = none ∧
    subobject T cs #[] bfTy [.member 2 1] = some (4, intTy) := ⟨rfl, rfl⟩

/-! ### Member access -/

def P : Program where
  target := "x86_64-linux"
  composites := cs
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def X : Ctx := { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P] }, act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

def ex (n : ExprNode) (ty : QualType) : Ast.Expr := .mk n ty .lvalue default

/-- The declared types of the fixtures' `struct pt` and `union u` objects, with `P`'s table. -/
def ptDecl : DeclTy := X.L.declTy 0 ptTy
def uDecl : DeclTy := X.L.declTy 0 (.mk (.composite 3) {} none)

def ptObj (size : Nat) : Mem := mem1 (blk0 ptDecl size 8 (.object true) .unit none false)

/-- `s.x` designates offset 4 of `s`'s object. -/
theorem member_offset :
    Red X (.op (.member (ex (.var (.local "s")) ptTy) 0 1) intTy [.loc (.blk 0 0 .whole) []]) (ptObj 16)
      (.loc (.blk 0 4 .whole) []) (ptObj 16) :=
  .member (mb := { name := some "x", type := intTy, offset := 4, align := 4 }) (sz := 16) rfl rfl
    (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
    (.blk (k := 4) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))

/-- `p->y` through a pointer to an object of 4 bytes (too small for a
`struct pt`) is undefined: the member is beyond the end of the object. -/
theorem member_beyond_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.member (ex (.var (.local "s")) ptTy) 0 2) longTy [.loc (.blk 0 0 .whole) []]) (ptObj 4) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | member hm _ _ _ hp =>
    simp only [X, Linked.comps, List.getElem?_cons_zero, P, cs, memberOf, ptComp] at hm
    cases hm
    cases hp with
    | blk hb _ _ _ _ h₂ =>
      simp only [ptObj, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      simp [blk0] at h₂

/-- `&p->c` with `p` one past the end of an array of one `struct pt` (a
pointer to offset 16 of its 16-byte object) is undefined, though `c` is
at offset 0: `p` designates no structure (C11 6.5.2.3p4). -/
theorem member_one_past_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.member (ex (.var (.local "s")) ptTy) 0 0) charTy [.loc (.blk 0 16 .whole) []]) (ptObj 16) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | member hm hsz hfit _ _ =>
    have e : compSize (X.L.comps X.act.unit) 0 = some 16 := rfl
    rw [e] at hsz; cases hsz
    cases hfit with
    | blk hb _ _ _ _ h₂ =>
      simp only [ptObj, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      simp [blk0] at h₂

/-- Two adjacent live objects of a `struct pt` each, blocks 0 and 1, and
an ambiguous pointer `amb 0 1 0` to them (one past block 0, or the start
of block 1), whose choice is not made yet. -/
def ptBlk : Block := blk0 ptDecl 16 8 (.object true) .unit none false

def ambMem : Mem :=
  { blocks := fun b => if b = 0 ∨ b = 1 then some ptBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def ambP : Ptr := .amb 0 1 0 .whole

theorem noConflict_nil₂ : NoConflict [[], []] := by
  intro i j f g _ hi _ hc
  obtain ⟨x, hx, -⟩ := hc
  have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
  subst this; cases hx

def charPtrTy : QualType := .mk (.pointer charTy) {} none
def ptPtrTy : QualType := .mk (.pointer ptTy) {} none

/-- `(*p)` for `struct pt *p`. -/
def derefP : Ast.Expr := ex (.deref (ex (.var (.local "p")) ptPtrTy) false) ptTy

/-- `e - 1` on a `char *` operand: `Red.ptrAdd` with element size 1. -/
def subOne (p : Ptr) (fp : Footprint) : RExpr :=
  .op (.ptrAdd (ex (.var (.local "q")) charPtrTy) (ex (.intConst 1) intTy) 1 true) charPtrTy
    [.val (.ptr p) fp, .val (.int 1) []]

/-- `p->c` (offset 0) with `p` ambiguous is defined, and commits `p` to
the object after it, the only one holding a whole `struct pt` from `p`
(C11 6.5.2.3p4): by the structure's size, not by the member's offset. -/
theorem member_amb_ok :
    Red X (.op (.member derefP 0 0) charTy [.loc ambP []])
      ambMem (.loc ambP []) (ambMem.commitAdd ambP 16) :=
  .member (mb := { name := some "c", type := charTy, offset := 0, align := 1 }) (sz := 16) rfl rfl
    (.ambUp (blk := ptBlk) (by simp [ambMem]) rfl (by decide) (by decide)) (by decide)
    (.ambZero ⟨ptBlk, by simp [ambMem], rfl⟩)

/-- `&p->c - 1`, with `p` ambiguous, is undefined: the member access
committed `p` to the object after it, and `&p->c` is the start of that
object, so `- 1` leaves it (6.5.6p8); it cannot reach back to the end of
the object before `p`. -/
theorem member_amb_sub_ub (r : RExpr) (m' : Mem)
    (h : Red X (.op (.member derefP 0 0) charTy
      [.loc ambP []]) ambMem r m') (q : Ptr) (fp : Footprint) (hr : r = .loc q fp) :
    ¬ ∃ r' m'', Red X (subOne q fp) m' r' m'' := by
  cases h with
  | defer => cases hr
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | member hm hsz hfit _ hp =>
    cases hr
    have e : compSize (X.L.comps X.act.unit) 0 = some 16 := rfl
    rw [e] at hsz; cases hsz
    have e₂ : memberOf (X.L.comps X.act.unit) 0 0 = some { name := some "c", type := charTy, offset := 0, align := 1 } :=
      rfl
    rw [e₂] at hm; cases hm
    have hn : ambMem.norm ambP = ambP := by simp [Mem.norm, Mem.choiceOf, ambMem, Mem.aliveB, ambP, ptBlk, blk0]
    rw [hn] at hp
    cases hp with
    | ambUp _ _ h₀ => exact absurd h₀ (by decide)
    | ambDown _ _ h₀ => exact absurd h₀ (by decide)
    | ambZero =>
    rintro ⟨r', m'', h'⟩
    cases h' with
    | ptrAdd _ hpa =>
      have hn' : (ambMem.commitAdd ambP ((16 : Nat) : Int)).norm (.amb 0 1 0 .whole) = .blk 1 0 .whole := by
        simp [Mem.norm, Mem.choiceOf, Mem.commitAdd, Mem.commit, ambMem, ambP]
      rw [hn'] at hpa
      cases hpa with
      | blk _ _ _ _ h₁ _ => simp at h₁
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => simp_all [subOne, vmStride]

/-- Without a member access, `p - 1` with `struct pt *p` ambiguous is
defined: it picks the object before `p` (one past its end, minus one
`struct pt`, which fits in it: `Mem.PtrAdd.ambDown`). -/
theorem amb_sub_ok :
    Red X (.op (.ptrAdd (ex (.var (.local "p")) ptPtrTy) (ex (.intConst 1) intTy) 16 true) ptPtrTy
        [.val (.ptr ambP) [], .val (.int 1) []])
      ambMem (.val (.ptr (.blk 0 0 .whole)) []) (ambMem.commitAdd ambP (-16)) :=
  .ptrAdd (n := 1) (sz := 16) (sub := true) noConflict_nil₂
    (.ambDown (blk := ptBlk) (by simp [ambMem]) rfl (by decide) (by decide))

/-- A table whose structure (8 bytes) lists a member at offset 12,
outside it; no table of the frontend's has one. -/
def badComp : Composite :=
  { tag := some "bad", isUnion := false,
    members := #[{ name := some "x", type := intTy, offset := 12, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def badX : Ctx :=
  { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[badComp] }] },
    act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

/-- A member beyond the end of its structure designates nothing, even
inside a larger object (`ptObj 16`): a member lies within its structure
(C11 6.7.2.1p15). -/
theorem member_outside_struct_ub (r : RExpr) (m' : Mem) :
    ¬ Red badX (.op (.member (ex (.var (.local "s")) (.mk (.composite 0) {} none)) 0 0) intTy
      [.loc (.blk 0 0 .whole) []]) (ptObj 16) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | member hm hsz _ hle _ =>
    have e : compSize (badX.L.comps badX.act.unit) 0 = some 8 := rfl
    rw [e] at hsz; cases hsz
    have e₂ : memberOf (badX.L.comps badX.act.unit) 0 0 = some { name := some "x", type := intTy, offset := 12, align := 4 } :=
      rfl
    rw [e₂] at hm; cases hm
    exact absurd hle (by decide)

/-- `struct fam { int n; int a[]; }`: 4 bytes, the flexible array member
`a` at offset 4, the structure's size (C11 6.7.2.1p18). -/
def famComp : Composite :=
  { tag := some "fam", isUnion := false,
    members := #[{ name := some "n", type := intTy, offset := 0, align := 4 },
      { name := some "a", type := .mk (.array intTy .incomplete) {} none, offset := 4, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := true, packed := false }

def famX : Ctx :=
  { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[famComp] }] },
    act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

/-- `s->a`, the flexible array member at the structure's size, in an
object of 16 bytes (room for three elements) is defined: a member may
start at the end of its structure. -/
theorem member_fam_at_size :
    Red famX (.op (.member (ex (.var (.local "s")) (.mk (.composite 0) {} none)) 0 1)
        (.mk (.array intTy .incomplete) {} none) [.loc (.blk 0 0 .whole) []]) (ptObj 16)
      (.loc (.blk 0 4 .whole) []) (ptObj 16) :=
  .member (mb := { name := some "a", type := .mk (.array intTy .incomplete) {} none, offset := 4, align := 4 })
    (sz := 4) rfl rfl
    (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
    (.blk (k := 4) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))

/-- A member of a structure value that is no lvalue (`f().x`, which the
frontend gives for a call returning a structure) is not a node of the
slice: `Red.member` needs the object's designator. -/
theorem member_needs_lvalue :
    ¬ NodeInSlice T #[] (.member (.mk (.var (.local "s")) ptTy .rvalue default) 0 1) intTy := by
  simp [NodeInSlice, Expr.cat]

/-! ### Bytes: padding and type punning -/

/-- Storing `s.c` (one byte at offset 0) leaves the padding byte at
offset 1 as it was (C17 6.2.6.1p6: the stored member's bytes only). -/
theorem member_store_keeps_padding (m' : Mem) (b off : Nat)
    (h : Mem.Store (mem1 (blk0 ptDecl 16 8 (.object true) .unit none false (.int 7)))
      (.int 1 true) 1 (.blk 0 0 .whole) (.int 5) b off m') : ∃ blk, m'.blocks 0 = some blk ∧ blk.contents 1 = .int 7 ∧ blk.contents 0 = .int 5 := by
  cases h with
  | mk hr hb _ he =>
    cases hr with
    | blk hb' =>
      simp only [mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      simp only [Mem.encode, Option.some.injEq] at he
      subst he
      exact ⟨_, by simp [Mem.update, Mem.commit, mem1]; rfl, by decide, by decide⟩

def unionObj : Mem :=
  (mem1 (blk0 uDecl 4 4 (.object true) .unit none false .undef)).update 0
    (Mem.setBytes (blk0 uDecl 4 4 (.object true) .unit none false .undef) 0 ((bytesOfInt 4 0x01020304).map .int))

/-- After `u.i = 0x01020304`, reading `u.b[0]` (a `char` at offset 0)
gives the low byte, 4 (C17 6.5.2.3p3, footnote 97: the bytes are
reinterpreted; little-endian). -/
theorem union_pun_low_byte :
    Mem.Load unionObj (.int 1 true) 1 (.blk 0 0 .whole) 0 0 unionObj (.int 4) := by
  refine .mk (blk := Mem.setBytes (blk0 uDecl 4 4 (.object true) .unit none false .undef) 0
    ((bytesOfInt 4 0x01020304).map .int)) (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  have hb : Mem.getBytes (Mem.setBytes (blk0 uDecl 4 4 (.object true) .unit none false .undef) 0
      ((bytesOfInt 4 0x01020304).map .int)) 0 (Chunk.int 1 true).size = [.int 4] := by decide
  have hv : (Val.int 4) = .int (intOfBytes true [4]) := by decide
  rw [hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) .nil) rfl

/-- A local array of at least 16 bytes is aligned to 16 (System V AMD64
ABI §3.1.2, as a global one is), a smaller one to its own alignment
(`localAlign`). -/
theorem local_array_align :
    localAlign T cs #[] { name := "a", type := .mk (.array intTy (.fixed 5)) {} none, align := 4, loc := default } = 16 ∧
      localAlign T cs #[] { name := "a", type := .mk (.array intTy (.fixed 3)) {} none, align := 4, loc := default } = 4 ∧
      localAlign T cs #[] { name := "a", type := ptTy, align := 8, loc := default } = 8 := by
  decide

def uTy : QualType := .mk (.composite 3) {} none
def uLv : LocalVar := { name := "u", type := uTy, align := 4, loc := default }
def uAct : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[uLv], body := .null },
    locals := fun x => if x = "u" then some 0 else none, va := none }
def uMem : Mem := mem1 (blk0 uDecl 4 4 (.object true) .unit none false .undef)

/-- `union u v = { .c = 1 };` (steps `steps`): the initialisation first sets
all four bytes of `v` to zero, the bytes of `i` that `c` does not cover
included (C17 6.2.6.1p7 leaves them unspecified; this semantics chooses
zero, `Step.initAgg`), so that reading `v.i` afterwards reads no
indeterminate byte; it is the only step (with an initialiser, `steps ≠ #[]`:
without one, `Step.initIndet` may also reset the bytes; and the initialiser
being no single expression for the whole union, `wholeInit`). -/
theorem union_init_zeroes (E : EnvSpec) (log : List Event) (steps : Array InitStep) (hs : steps ≠ #[])
    (hw : wholeInit steps = false) (k : Cont) (stk : List Frame)
    (ev : Option Event) (s' : State) (h : Step X.L E log (.stmt (.init "u" steps) k uAct stk uMem) ev s') :
    ev = none ∧ s' = .stmt .null (.initRest 0 uTy steps.toList k) uAct stk
      (uMem.update 0 (Mem.setBytes (blk0 uDecl 4 4 (.object true) .unit none false .undef) 0 (List.replicate 4 (.int 0)))) := by
  have hlv : uAct.localVar "u" = some uLv := rfl
  cases h with
  | initS _ hl hco =>
    rw [hlv] at hl; cases hl
    rcases hco with hco | hco
    · cases hco
    · simp [hw] at hco
  | initIndet => exact absurd rfl hs
  | initAgg hb hl _ _ hn hblk _ _ =>
    rw [hlv] at hl; cases hl
    have e : objSize X.L.target (X.L.comps uAct.unit) (X.L.enums uAct.unit) uLv.type.ty = some 4 := rfl
    rw [e] at hn; cases hn
    simp only [uAct, ↓reduceIte, Option.some.injEq] at hb; subst hb
    simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hblk; subst hblk
    exact ⟨rfl, rfl⟩

/-! ### Compatibility across units -/

def abComp : Composite :=
  { tag := some "ab", isUnion := false,
    members := #[{ name := some "a", type := intTy, offset := 0, align := 4 },
      { name := some "b", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- Unit 0 has two entries with the same members, unit 1 one. -/
def LAB : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[abComp, abComp] }, { P with composites := #[abComp] }] }

/-- Within one unit, two entries are two types (C17 6.7.2.3p5) even with
the same members (`Linked.CompatBy` relates an entry only to itself
there); across units, entries with the same members are compatible
(6.2.7p1). -/
theorem compat_same_unit_by_entry :
    ¬ LAB.CompatTy 0 0 (.composite 0) (.composite 1) ∧ LAB.CompatTy 0 1 (.composite 1) (.composite 0) := by
  refine ⟨?_, ⟨fun a b => a == 1 && b == 0, ?_, fun h => absurd h (by decide), by decide⟩⟩
  · rintro ⟨R, -, hd, h⟩
    simp only [tyCompatIn] at h
    exact absurd (hd rfl 0 1 h) (by decide)
  · intro a b h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨abComp, abComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩

def baComp : Composite :=
  { abComp with members := #[{ name := some "b", type := intTy, offset := 0, align := 4 },
      { name := some "a", type := intTy, offset := 4, align := 4 }] }

/-- A structure holding entry 0 of its unit's table. -/
def outComp : Composite :=
  { tag := some "out", isUnion := false,
    members := #[{ name := some "s", type := .mk (.composite 0) {} none, offset := 0, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- Unit 0 has `struct ab { int a, b; }`, unit 1 `struct ab { int b, a; }`,
each held by a `struct out`. -/
def LOut : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[abComp, outComp] },
  { P with composites := #[baComp, outComp] }] }

/-- Compatibility compares the members' types too, through the tables
(C17 6.2.7p1): the two `struct out`, alike member by member, are not
compatible, as the structures they hold are not. -/
theorem compat_members_deep : ¬ LOut.CompatTy 0 1 (.composite 1) (.composite 1) := by
  rintro ⟨R, hR, -, h⟩
  simp only [tyCompatIn] at h
  obtain ⟨c, c', h1, h2, hm⟩ := hR 1 1 h
  have e1 : (LOut.comps 0)[1]? = some outComp := rfl
  have e2 : (LOut.comps 1)[1]? = some outComp := rfl
  rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
  have h00 : R 0 0 = true := by
    obtain ⟨-, -, hm⟩ := hm.2.2 rfl
    change _ ∧ _ at hm
    simp [outComp, memberMatch] at hm
    rw [qtCompatIn] at hm
    simp only [tyCompatIn, Bool.and_eq_true] at hm
    exact hm.2
  obtain ⟨d, d', h3, h4, hm'⟩ := hR 0 0 h00
  have e3 : (LOut.comps 0)[0]? = some abComp := rfl
  have e4 : (LOut.comps 1)[0]? = some baComp := rfl
  rw [e3] at h3; rw [e4] at h4; cases h3; cases h4
  obtain ⟨-, -, hm'⟩ := hm'.2.2 rfl
  change _ ∧ _ at hm'
  simp [abComp, baComp, memberMatch] at hm'

end VerifiedCC.C.SemTestsStructs
