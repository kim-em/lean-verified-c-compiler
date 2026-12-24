/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR1
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsVolatile

/-!
# Regression tests of the C semantics: small constructs

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), of the small constructs of docs/C-SEMANTICS.md, *Small
constructs*; `scripts/mutation_check.py` checks that they reject their
mutations:

* enumerated types across units (C11 6.2.7p1, `enumMatch`,
  `Linked.enumRel`): `enum_match` (the same tag and constants, in any
  order; not other constants, another tag or another compatible type),
  `enumRel_units` (by constants across units, by entry within one);
* identity casts (6.5.4): `cast_ptr_identity`, `cast_comp_no_conv` (a
  structure's is `Red.castAgg`, `SemTestsStructAbi.cast_agg_identity`),
  `cast_ptr_identity_atomic` (pointers to atomic and complex types),
  `cast_identity_inSlice`;
* the 128-bit integer types and the floating types (6.3.1.4):
  `wide_toFlt` (rounded, `UINT128_MAX` to `float` an infinity),
  `flt_toWide` (truncated; `0x1p127` in `unsigned __int128`'s range;
  `1e300` out of range has no conversion);
* `nullptr_t` (C23 6.2.5p23, 7.21.2): `nullptr_load`,
  `nullptr_load_frag` (a stored null pointer), `nullptr_load_bad_rep_ub`,
  `nullptr_load_undef_ub`, `nullptr_load_placement_ub` (a pointer's byte
  zero in some placement only), `nullptr_load_dead_ub`, `nullptr_conv`,
  `nullptr_conv_void_none`, `nullptr_assign`, `nullptr_cmp`,
  `nullptr_init`, `nullptr_init_void_ub`, `nullptr_zero_vol_none`;
* GNU `i += p` (`intPtrAddAssign`): `intPtrAdd_step`, `intPtrAdd_long`,
  `intPtrAdd_read_conflict_ub`, `intPtrAdd_funPtr_out` (GNU's
  function-pointer arithmetic, outside the slice), `intPtrAdd_funPtr_no_step`,
  `intPtrAdd_dead_ub`, `intPtrAdd_oob_ub`, `intPtrAdd_int_high_ub` (an
  address above `INT_MAX` into an `int`);
* `#pragma` (6.10.6): `pragma_noop`, `pragma_fenv_stuck`;
* a declaration without an initialiser reached again (6.8p3):
  `init_indet`;
* GNU range designators: `range_temp_first` (the step that sets the
  temporary runs first), `range_temp_order` (a step that reads it does
  not run before), `range_temps_in_order` (nor does a later range's);
* returning from a `_Noreturn` function (C11 6.7.4p8):
  `noreturn_ret_ub`, `noreturn_cross_unit`, `noreturn_ext_ret_ub` (an
  external one), `noreturn_ext_bad_ret` (not for a malformed return).
-/

namespace VerifiedCC.C.SemTestsSmallGaps

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-! ### Enumerated types across units -/

/-- `enum e { A, B }`, complete, compatible with `unsigned int` (GCC's
choice for non-negative constants). -/
def enumAB : EnumInfo :=
  { tag := some "e", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)],
    complete := true }

/-- `enum e { B = 1, A = 0 }`: the same constants in another order. -/
def enumBA : EnumInfo := { enumAB with enumerators := #[("B", 1), ("A", 0)] }

/-- `enum e { A, B = 2 }`: another value. -/
def enumAB2 : EnumInfo := { enumAB with enumerators := #[("A", 0), ("B", 2)] }

/-- `enum e { A, C }`: another name for the second constant, of the same
value. -/
def enumAC : EnumInfo := { enumAB with enumerators := #[("A", 0), ("C", 1)] }

/-- `enum e { A }`: fewer constants. -/
def enumA : EnumInfo := { enumAB with enumerators := #[("A", 0)] }

/-- `enum d { A, B }`: another tag. -/
def enumD : EnumInfo := { enumAB with tag := some "d" }

/-- `enum e { A, B }` packed (`unsigned char`, GCC's `packed`). -/
def enumPacked : EnumInfo := { enumAB with compatible := .uchar }

/-- `enum e;` (a GNU forward reference), incomplete. -/
def enumFwd : EnumInfo := { enumAB with enumerators := #[], complete := false }

/-- Two enumerated types of two units are compatible exactly when they
have the same tag and the same constants, in any order (C11 6.2.7p1); an
incomplete one is compatible with any of its tag. The compatible integer
type must agree too (a restriction for packed enums). -/
theorem enum_match :
    enumMatch enumAB enumBA = true ∧ enumMatch enumAB enumAB2 = false ∧ enumMatch enumAB enumA = false ∧
      enumMatch enumA enumAB = false ∧ enumMatch enumAB enumD = false ∧ enumMatch enumAB enumPacked = false ∧
      enumMatch enumFwd enumAB = true ∧ enumMatch enumD enumFwd = false ∧ enumMatch enumAB enumAC = false := by
  decide +kernel

def unitE1 : Program := { unitA with enums := #[enumD, enumAB] }

def unitE2 : Program := { unitA with enums := #[enumBA, enumAB2] }

def LEn : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE1, unitE2] }

/-- Across units, entries are compared by their constants, not by their
index in the tables: entry 1 of the first unit (`enum e { A, B }`) is
compatible with entry 0 of the second (`enum e { B = 1, A = 0 }`), not
with entry 1 (`enum e { A, B = 2 }`); entry 0 of the first (`enum d`)
with neither. Within one unit, an entry is compatible only with itself. -/
theorem enumRel_units :
    (LEn.enumRel 0 1).rel 1 0 = true ∧ (LEn.enumRel 0 1).rel 1 1 = false ∧ (LEn.enumRel 0 1).rel 0 0 = false ∧
      (LEn.enumRel 1 0).rel 0 1 = true ∧ (LEn.enumRel 0 0).rel 1 1 = true ∧ (LEn.enumRel 0 0).rel 0 1 = false ∧
      (LEn.enumRel 0 1).rel 2 0 = false := by
  decide +kernel

/-- The type `enum e` of the two units is the same type for function
compatibility across them (`tyCompatIn`, through `Linked.enumRel`). -/
theorem enum_tyCompat :
    tyCompatIn (fun _ _ => false) (LEn.enumRel 0 1) (.enum 1) (.enum 0) = true ∧
      tyCompatIn (fun _ _ => false) (LEn.enumRel 0 1) (.enum 1) (.enum 1) = false := by
  decide +kernel

/-! ### Identity casts -/

/-- `(int *)p` with `p` an `int *` is `p` (C11 6.5.4p5; 6.3p2). -/
theorem cast_ptr_identity (m : Mem) (p : Ptr) :
    Conv T P m .cast (.pointer intTy) (.pointer intTy) (.ptr p) m (.ptr p) :=
  .castPtr rfl (by decide)

/-- `_Atomic(int) *`. -/
def atomicPtr : CType := .pointer (.mk (.atomic (.int .int) 4 4) {} none)

/-- `A *` with `typedef _Atomic(int) A;`: the same type, spelt with the
`typedef` name. -/
def atomicPtrA : CType := .pointer (.mk (.atomic (.int .int) 4 4) {} (some "A"))

/-- `(_Atomic(int) *)p` and `(double _Complex *)p` for a `p` of that type
are the value itself (6.3p2), and are in the slice (`tyCompat` relates
each type to itself, 6.2.7p1); so is `(_Atomic(int) *)p` for an `A *p`. -/
theorem cast_ptr_identity_atomic (m : Mem) (p : Ptr) :
    Conv T P m .cast atomicPtr atomicPtr (.ptr p) m (.ptr p) ∧
      Conv T P m .cast atomicPtrA atomicPtr (.ptr p) m (.ptr p) ∧
      Conv T P m .cast (.pointer (.mk (.complex .double) {} none)) (.pointer (.mk (.complex .double) {} none)) (.ptr p) m
        (.ptr p) ∧ tyCompat atomicPtr atomicPtr = true ∧ ConvInSlice T #[] .cast atomicPtr atomicPtr :=
  ⟨.castPtr rfl (by decide +kernel), .castPtr rfl (by decide +kernel),
    .castPtr rfl (by decide +kernel), by decide +kernel,
    by unfold ConvInSlice; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl ⟨_, rfl, by decide +kernel⟩⟩)))))))⟩

/-- No value conversion casts a structure to its own type: GNU's cast of
one (GCC's manual, *Cast to a Union Type*) is `Red.castAgg`, which gives
its footprint the mark of a temporary when it has an array part. -/
theorem cast_comp_no_conv (m m' : Mem) (v v' : Val) :
    ¬ Conv T P m .cast (.composite 0) (.composite 0) v m' v' := by
  intro h
  cases h <;> simp_all [intKindIn]

/-- Both casts are in the slice; a cast of a pointer to an incompatible
pointer type is a `pointerToPointer` conversion, not an identity cast. -/
theorem cast_identity_inSlice :
    ConvInSlice T #[] .cast (.pointer intTy) (.pointer intTy) ∧ ConvInSlice T #[] .cast (.composite 3) (.composite 3) ∧
      ¬ CastSame (.pointer intTy) (.pointer (.mk (.int .long) {} none)) := by
  refine ⟨by unfold ConvInSlice; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl ⟨_, rfl, by decide⟩⟩))))))),
    by unfold ConvInSlice; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩))))))), ?_⟩
  rintro (⟨q, hq, hc⟩ | ⟨c, hc, -⟩)
  · cases hq; exact absurd hc (by decide)
  · cases hc

/-! ### The 128-bit integer types and the floating types -/

/-- `(double)(__int128)2^100` is `2^100`, exactly; `(float)UINT128_MAX`
is `+inf`, as GCC's `__floatuntisf` gives (F.3, rounding to nearest
overflows to an infinity). -/
theorem wide_toFlt (m : Mem) :
    Conv T P m .cast (.int .int128) (.float .double) (.int (2 ^ 100)) m (.f64 0x4630000000000000) ∧
      Conv T P m .assign (.int .uint128) (.float .float) (.int (2 ^ 128 - 1)) m (.f32 SemTestsFloat.inf32) :=
  ⟨.wideToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel),
    .wideToFlt (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel)⟩

/-- `(__int128)0x1p100` is `2^100`, and `(__int128)-2.5` is `-2`
(truncated, 6.3.1.4p1); `(unsigned __int128)0x1p127` is `2^127`, in the
unsigned range only; `(unsigned __int128)1e300` is out of range, so
it has no conversion: undefined (6.3.1.4p1). -/
theorem flt_toWide (m m' : Mem) (r : Val) :
    Conv T P m .cast (.float .double) (.int .uint128) (.f64 0x47E0000000000000) m (.int (2 ^ 127)) ∧
      Conv T P m .cast (.float .double) (.int .int128) (.f64 0x4630000000000000) m (.int (2 ^ 100)) ∧
      Conv T P m .cast (.float .float) (.int .int128) (.f32 SemTestsFloat.negTwoPt5f) m (.int (-2)) ∧
      ¬ Conv T P m .cast (.float .double) (.int .uint128) (.f64 SemTestsFloat.e300) m' r := by
  refine ⟨.fltToWide (.inr rfl) rfl rfl rfl (by decide) (by decide +kernel),
    .fltToWide (.inr rfl) rfl rfl rfl (by decide) (by decide +kernel),
    .fltToWide (.inr rfl) rfl rfl rfl (by decide) (by decide +kernel), fun h => ?_⟩
  cases h with
  | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
  | fltToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
  | fltToWide _ hs hf hd _ hr =>
    cases hs; cases hd
    cases (hf.symm.trans (rfl : fltFmt T .double = some .f64))
    have : fltToInt T .uint128 .f64 (.f64 SemTestsFloat.e300) = none := by decide +kernel
    rw [this] at hr; cases hr
  | fltToFlt _ _ _ hd => cases hd
  | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-! ### `nullptr_t` -/

def npTy : QualType := .mk .nullptr {} none

def boolQT : QualType := .mk (.int .bool) {} none

def B0 : Block := blk0 (fixTy npTy) 8 8 (.object true) .unit none false

/-- An 8-byte zeroed object at block 0, aligned to 8. -/
def ptrObj : Mem := mem1 B0

/-- The same object, dead. -/
def deadObj : Mem := mem1 { blk0 (fixTy npTy) 8 8 (.object true) .unit none false with alive := false }

def npVar : Ast.Expr := .mk (.var (.local "n")) npTy .lvalue default

def npLoad : RExpr := .op (.conv .lvalue npVar false false []) npTy [.loc (.blk 0 0 .whole) []]

def npE : Ast.Expr := .mk (.intConst 0) npTy .rvalue default

theorem exposeZeros (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeZeros m l)

/-- Reading a `nullptr_t` object is `nullptr` (C23 6.3.2.1p2), an access
of a pointer's size in the footprint: its bytes, read as an unsigned
integer, are zero. -/
theorem nullptr_load :
    Red ctxA npLoad ptrObj (.val (.int 0) [⟨false, 0, 0, 8, false, false, false, .plain⟩]) (ptrObj.commit (.blk 0 0 .whole) true) := by
  refine .loadNullptr rfl rfl (.mk (blk := B0) (.blk rfl rfl rfl (by decide)
    (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl ?_) (by simp [WriteClash])
  exact Mem.Decode.int (s := false) (n := 8) (ints := [0, 0, 0, 0, 0, 0, 0, 0])
    (exposeZeros (ptrObj.commit (.blk 0 0 .whole) true) [0, 0, 0, 0, 0, 0, 0, 0]) rfl

/-- The object holding a stored null pointer (`encode .ptr` stores its
fragments). -/
def nullFragObj : Mem := mem1 { B0 with contents := fun i => .frag (.addr 0) i }

/-- A stored null pointer represents `nullptr` too: its bytes are zero by
value (C23 7.21.2). -/
theorem nullptr_load_frag :
    ∃ m', Red ctxA npLoad nullFragObj (.val (.int 0) [⟨false, 0, 0, 8, false, false, false, .plain⟩]) m' := by
  refine ⟨nullFragObj.commit (.blk 0 0 .whole) true, .loadNullptr rfl rfl (.mk (blk := { B0 with contents := fun i => .frag (.addr 0) i })
    (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl ?_) (by simp [WriteClash])⟩
  have he : ∀ m : Mem, ∀ l : List Nat, Mem.ExposeFrags m (l.map fun i => .frag (.addr 0) i) m := by
    intro m l; induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .fragLive trivial .addr ih
  exact Mem.Decode.int (s := false) (n := 8) (ints := [0, 0, 0, 0, 0, 0, 0, 0]) (he _ (List.range 8)) rfl

/-- The object with its low byte set to 1 (through a character type). -/
def badObj : Mem := mem1 { B0 with contents := fun i => if i = 0 then .int 1 else .int 0 }

/-- Reading a `nullptr_t` object whose bytes are not a null pointer's
representation is undefined (C23 7.21.2p3). -/
theorem nullptr_load_bad_rep_ub : RedUB ctxA npLoad badObj := by
  refine .nullptrAccess ⟨rfl, rfl⟩ .refl ?_
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | loadNullptr _ _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb' =>
        simp only [badObj, mem1] at hb' hb; cases hb; cases hb'
        generalize hv : (Val.int 0) = v at hd
        have hbs : ∀ m'' : Mem, Mem.intBytes m'' (Mem.getBytes { B0 with contents := fun i => if i = 0 then .int 1 else .int 0 } 0 8) =
            some [1, 0, 0, 0, 0, 0, 0, 0] := fun _ => rfl
        cases hd with
        | int _ hi => cases (hbs _).symm.trans hi; revert hv; decide
        | indet _ _ _ hi => cases (hbs _).symm.trans hi
  | load _ hacc => cases hacc
  | loadAgg _ _ hc => exact nomatch hc

/-- Reading an uninitialised `nullptr_t` object is undefined (C23
7.21.2p3: no null pointer's representation). -/
theorem nullptr_load_undef_ub : RedUB ctxA npLoad (mem1 (blk0 (fixTy npTy) 8 8 (.object true) .unit none false .undef)) := by
  refine .nullptrAccess ⟨rfl, rfl⟩ .refl ?_
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | loadNullptr _ _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb' =>
        simp only [mem1] at hb' hb; cases hb; cases hb'
        generalize hv : (Val.int 0) = v at hd
        have hbs : ∀ m'' : Mem, Mem.intBytes m'' (Mem.getBytes (blk0 (fixTy npTy) 8 8 (.object true) .unit none false .undef) 0 8) =
            none := fun _ => rfl
        cases hd with
        | int _ hi => cases (hbs _).symm.trans hi
        | indet => split at hv <;> cases hv
  | load _ hacc => cases hacc
  | loadAgg _ _ hc => exact nomatch hc

theorem exposeFrags_noFrag {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m')
    (hb : bs.all (fun b => match b with | .frag .. => false | _ => true) = true) : m' = m := by
  induction h with
  | nil => rfl
  | fragLive => simp at hb
  | fragDead => simp at hb
  | other _ _ ih => simp only [List.all_cons, Bool.and_eq_true] at hb; exact ih hb.2

/-- A `nullptr_t` object at 16 whose low byte is a copy of the low byte
of a pointer to block 1, not yet placed; the other bytes are zero. -/
def pBlk0 : Block :=
  { size := 8, align := 8, contents := fun i => if i = 0 then .frag (.blk 1 0 .whole) 0 else .int 0, alive := true,
    addr := some 16, exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := fixTy npTy }

def pmem : Mem :=
  { blocks := fun b => if b = 0 then some pBlk0 else if b = 1 then some SemTestsVolatile.bBlk1 else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `pmem` with block 1 placed at `a`. -/
def pmemAt (a : Nat) : Mem := pmem.update 1 { SemTestsVolatile.bBlk1 with addr := some a }

theorem pmem_reveal (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) : pmem.Reveal 1 (pmemAt a) a := by
  refine .fresh rfl rfl rfl ⟨Nat.mod_one _, by omega, by simp [SemTestsVolatile.bBlk1, Mem.addrBound]; omega,
    fun b' bk' a' hne hb' ha' _ => ?_, _, SemTestsVolatile.placement2 (pl := fun b => if b = 1 then a else 16)
      (fun b bk h => ?_) (by simp; omega) rfl, by simp⟩
  · by_cases h0 : b' = 0
    · subst h0; simp [pmem] at hb'; subst hb'; simp [pBlk0] at ha'; subst ha'; right; simp [pBlk0]; omega
    · simp [pmem, h0, hne] at hb'
  · simp only [pmem] at h
    split at h
    · cases h; subst_vars; simp [pBlk0, Mem.addrBound]
    · split at h
      · cases h; subst_vars; simp [SemTestsVolatile.bBlk1, Mem.addrBound]; omega
      · cases h

/-- The bytes read, once block 1 is at `a`: the low byte of `a`, then
zeros. -/
theorem pmem_bytes (a : Nat) (m' : Mem)
    (h : Mem.ExposeFrags (pmemAt a) (.frag (.blk 1 0 .whole) 0 :: ([0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int) m') :
    Mem.intBytes m' (.frag (.blk 1 0 .whole) 0 :: ([0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int) =
      some ((bytesOfInt 8 a).getD 0 0 :: [0, 0, 0, 0, 0, 0, 0]) := by
  cases h with
  | fragDead hd => exact absurd ⟨_, rfl, rfl⟩ hd
  | other hne => exact absurd rfl (hne _ _)
  | fragLive _ hp hr =>
    cases exposeFrags_noFrag hr rfl
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hrev hb' =>
        cases hrev with
        | fresh hb₁ _ ha => simp [pmemAt, Mem.update] at hb₁; subst hb₁; cases ha
        | known hb₁ _ _ =>
          simp [pmemAt, Mem.update] at hb₁ hb'; subst hb₁; subst hb'
          simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.update, SemTestsVolatile.bBlk1]

/-- With block 1 at `0x1001`, the object's low byte is 1: no null
pointer's representation, so the read has no step. -/
theorem nullptr_load_no_step_1001 : ¬ ∃ r' m', Red ctxA npLoad (pmemAt 0x1001) r' m' := by
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | loadNullptr _ _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb' =>
        simp only [pmemAt, pmem, Mem.update] at hb' hb; simp at hb hb'; subst hb; subst hb'
        change Mem.Decode _ _ (.frag (.blk 1 0 .whole) 0 :: ([0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int) _ _ at hd
        generalize hv : (Val.int 0) = v at hd
        cases hd with
        | int he hi => rw [pmem_bytes _ _ he] at hi; cases hi; revert hv; decide
        | indet _ _ he hi => rw [pmem_bytes _ _ he] at hi; cases hi
  | load _ hacc => cases hacc
  | loadAgg _ _ hc => exact nomatch hc

/-- **So reading it is undefined** (C23 7.21.2p3), though the placement
of block 1 at `0x1000` would make the byte zero: the placement is not
angelic (`RedUB.nullptrAccess` with `Mem.RevealMore`). -/
theorem nullptr_load_placement_ub : RedUB ctxA npLoad pmem :=
  .nullptrAccess ⟨rfl, rfl⟩ (.step (pmem_reveal 0x1001 (by decide) (by decide)) .refl) nullptr_load_no_step_1001

/-- Reading a dead `nullptr_t` object is undefined (C11 6.2.4p2). -/
theorem nullptr_load_dead_ub : RedUB ctxA npLoad deadObj := by
  refine .nullptrAccess ⟨rfl, rfl⟩ .refl ?_
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | loadNullptr _ _ hl =>
    cases hl with
    | mk hr => cases hr with
      | blk hb ha => simp only [deadObj, mem1] at hb; cases hb; cases ha
  | load _ hacc => cases hacc
  | loadAgg _ _ hc => exact nomatch hc

/-- `(_Bool)nullptr` is 0 and `(nullptr_t)0` is `nullptr` (C23 6.3.1.2,
6.3.2.4); both conversions are in the slice, so a missing value (`.void`,
from a function reaching its `}`), which has neither, is undefined to use
(6.9.1p12) rather than outside the domain. -/
theorem nullptr_conv (m : Mem) :
    Conv T P m .toBool .nullptr (.int .bool) (.int 0) m (.int 0) ∧
      Conv T P m .nullToPointer (.int .int) .nullptr (.int 0) m (.ptr (.addr 0)) ∧
      ConvInSlice T #[] .toBool .nullptr (.int .bool) ∧ ConvInSlice T #[] .nullToPointer (.int .int) .nullptr := by
  refine ⟨.toBool (t := false) rfl, .nullInt, .inr rfl, .inr rfl⟩

theorem nullptr_conv_void_none (m m' : Mem) (v : Val) :
    ¬ Conv T P m .toBool .nullptr (.int .bool) .void m' v ∧ ¬ Conv T P m .nullToPointer (.int .int) .nullptr .void m' v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals cases h <;> simp_all [truth]

/-- `n = 0` and `n = nullptr` store a null pointer's representation, and
their value is `nullptr`. -/
theorem nullptr_assign (v : Val) (hv : v = .int 0 ∨ v = .ptr (.addr 0)) :
    ∃ m', Red ctxA (.op (.assign npVar npE) npTy [.loc (.blk 0 0 .whole) [], .val v []]) ptrObj
      (.val (.int 0) [⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' ∧
      ∀ i < 8, (m'.blocks 0).map (·.contents i) = some (.frag (.addr 0) i) := by
  refine ⟨_, .assignNullptr rfl rfl (by rcases hv with rfl | rfl <;> trivial) (noConflict_nil_left _)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl (by writable_bytes) rfl) ?_, ?_⟩
  · unfold WriteClash Touch.Same
    decide
  · decide

/-- `nullptr == nullptr` is 1 and `nullptr != nullptr` is 0 (C23 6.5.9);
also with a null pointer constant converted to `nullptr_t`. -/
theorem nullptr_cmp (m : Mem) :
    Red ctxA (.op (.cmp .eq .pointer npE npE false) intTy [.val (.int 0) [], .val (.int 0) []]) m (.val (.int 1) []) m ∧
      Red ctxA (.op (.cmp .ne .pointer npE npE false) intTy [.val (.int 0) [], .val (.int 0) []]) m
        (.val (.int 0) []) m ∧
      Red ctxA (.op (.cmp .eq .pointer npE npE false) intTy [.val (.int 0) [], .val (.ptr (.addr 0)) []]) m
        (.val (.int 1) []) m :=
  ⟨.cmpNullptr (.inl rfl) rfl rfl trivial trivial (.inl rfl) (noConflict_nil_left _),
    .cmpNullptr (.inr rfl) rfl rfl trivial trivial (.inl rfl) (noConflict_nil_left _),
    .cmpNullptr (.inl rfl) rfl rfl trivial trivial (.inl rfl) (noConflict_nil_left _)⟩

/-- `nullptr_t n = nullptr;` stores a null pointer's representation: its
eight fragments. -/
theorem nullptr_init (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) :
    ∃ m', Step L2 E log (.expr (.val (.int 0) []) (.init 0 0 npTy) k a stk ptrObj) none (.stmt .null k a stk m') ∧
      ∀ i < 8, (m'.blocks 0).map (·.contents i) = some (.frag (.addr 0) i) :=
  ⟨_, .initNullptr rfl rfl trivial
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl rfl),
    by decide⟩

/-- `volatile nullptr_t`. -/
def vnpTy : QualType := .mk .nullptr { volatile := true } none

/-- The zero step of a volatile `nullptr_t` object (`volatile nt a[2] =
{};` gives one per element) makes no volatile write: it has no rule, as
the explicit `nullptr` initialisation of a volatile object has none
(both outside the domain). -/
theorem nullptr_zero_vol_none (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) (ev : Event) (s : State) :
    ¬ Step L2 E log (.stmt .null (.initRest 0 vnpTy [.zero #[]] k) a stk m) (some ev) s := by
  intro h
  cases h with
  | initZeroVol hsub _ _ _ _ _ _ _ _ hnp =>
    simp [subobject] at hsub; obtain ⟨-, rfl⟩ := hsub; exact hnp rfl

/-- `nullptr_t n = f();` with `f` reaching its `}`: the missing value is
undefined (C11 6.9.1p12). -/
theorem nullptr_init_void_ub (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.expr (.val .void []) (.init 0 0 npTy) k a stk m) none .wrong :=
  .initNullptrUB rfl rfl id

/-! ### GNU `i += p` -/

def bVar : Ast.Expr := .mk (.var (.local "b")) boolQT .lvalue default

def pE : Ast.Expr := .mk (.var (.local "p")) ptrTy .rvalue default

def ipaN : ExprNode := .intPtrAddAssign bVar pE 4 .toBool

def ipaR (p : Ptr) : RExpr := .op ipaN boolQT [.loc (.blk 0 0 .whole) [], .val (.ptr p) []]

theorem noConflict_nil_right (f : Footprint) : NoConflict [f, []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- A compound assignment whose right operand touched nothing passes its
conflict check. -/
theorem compoundNC_nil_right (f : Footprint) (t : Touch) : CompoundNoConflict f t [] :=
  ⟨noConflict_nil_right f, by rintro ⟨x, -, y, hy, -⟩; simp at hy⟩

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

/-- `_Bool b = 0; b += p;` (GNU: `b = (_Bool)(b + p)`): `p + 0`, a
pointer to a live object, is true, so `b` becomes 1 (6.3.1.2). -/
theorem intPtrAdd_step :
    ∃ m', Red ctxA (ipaR (.blk 0 4 .whole)) ptrObj (.val (.int 1) [⟨false, 0, 0, 1, false, false, false, .plain⟩, ⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' := by
  refine ⟨_, .intPtrAdd (x := 0) (c := .bool) (al := 1) (b := 0) (off := 0) (m₁ := ptrObj.commit (.blk 0 0 .whole) true)
    (m₂ := (ptrObj.commit (.blk 0 0 .whole) true).commitAdd (.blk 0 4 .whole) ((0 : Int) * ((4 : Nat) : Int))) rfl rfl (compoundNC_nil_right _ _)
    (.ofLoad (.mk (.blk (blk := B0) rfl rfl rfl (by decide) (aligned_of _ _ _ 0 1 rfl (Nat.one_dvd _) (Nat.one_dvd _))) rfl
      (.bool (exposeInts _ [0]) rfl (by decide))) (by simp))
    (.blk (blk := B0) rfl rfl rfl (by decide) (by decide) (by decide)) (.toBool (t := true) rfl)
    (.mk (blk := B0) (.blk (blk := B0) rfl rfl rfl (by decide) (aligned_of _ _ _ 0 1 rfl (Nat.one_dvd _)
      (Nat.one_dvd _))) rfl (by writable_bytes) rfl) ?_ (fun _ _ h h' => by cases h; cases h') ⟨_, rfl⟩⟩
  unfold WriteClash Touch.Same
  decide

def longQT : QualType := .mk (.int .long) {} none

def lVar : Ast.Expr := .mk (.var (.local "i")) longQT .lvalue default

/-- A 16-byte shared object at address 4096: a `long` 1 at offset 0. -/
def lBlk : Block := { blk0 (fixTy (fxArr (fxQ .long) 2)) 16 8 (.object true) .unit (some 4096) true with
  contents := fun i => if i = 0 then .int 1 else .int 0 }

def lObj : Mem := mem1 lBlk

/-- `lObj` after the conversion exposes block 0 (already exposed). -/
def lObj' : Mem := lObj.update 0 { lBlk with exposed := true }

/-- `long i = 1; i += p;` with `p` an `int *` to offset 8 of the object
at 4096: `p + 1` is at 4108, and `i` becomes 4108 (`pointerToInt`). -/
theorem intPtrAdd_long :
    ∃ m', Red ctxA (.op (.intPtrAddAssign lVar pE 4 .pointerToInt) longQT [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 8 .whole)) []])
      lObj (.val (.int 4108) [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' := by
  apply Exists.intro
  apply Red.intPtrAdd (x := 1) (c := .int 8 true) (al := 8) (b := 0) (off := 0) (m₁ := lObj) (q' := .blk 0 12 .whole)
    rfl rfl (compoundNC_nil_right _ _)
  · exact .ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
      (.int (ints := [1, 0, 0, 0, 0, 0, 0, 0]) (by exact exposeInts _ [1, 0, 0, 0, 0, 0, 0, 0]) rfl)) (by simp)
  · exact .blk rfl rfl rfl (by decide) (by decide) (by decide)
  · show Conv T _ lObj .pointerToInt ptrTy.ty longQT.ty (.ptr (.blk 0 12 .whole)) lObj' (.int 4108)
    refine .ptrToInt (k := .long) (a := BitVec.ofNat 64 (4096 + 12)) rfl (by decide) ?_ ?_ ?_
    · exact ⟨_, rfl, rfl⟩
    · exact Mem.PtrToInt.blk (blk := lBlk) rfl (by decide) (.mk (blk := lBlk) (.known rfl rfl rfl) rfl)
    · decide
  · exact .mk (m := lObj') (blk := { lBlk with exposed := true })
      (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl (by writable_bytes) rfl
  · unfold WriteClash Touch.Same
    decide
  · intro _ _ h h'; cases h; cases h'
  · exact ⟨_, rfl⟩

def ucIQT : QualType := .mk (.int .uchar) {} none
def cVar : Ast.Expr := .mk (.var (.local "c")) ucIQT .lvalue default

/-- The two bytes' declaration: `struct { unsigned char c; char d; }`. -/
def cdComp : Composite :=
  { tag := none, isUnion := false, size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "c", type := ucIQT, offset := 0, align := 1 },
      { name := some "d", type := fxQ .char, offset := 1, align := 1 }] }

/-- Two bytes at address 16: `c` (offset 0, an `unsigned char`, never
written, not `register`-like) and the `char` it is added to (offset 1). -/
def cBlk : Block :=
  blk0 (.declared { target := .x86_64_linux, unit := 0, comps := #[cdComp], enums := #[], type := .mk (.composite 0) {} none })
    2 1 (.object true) .unit (some 16) true .undef
def cObj : Mem := mem1 cBlk
/-- `cObj` once `c`'s byte is picked as 0. -/
def cBlk0 : Block := Mem.setBytes cBlk 0 [.int 0]
def cObj0 : Mem := cObj.update 0 cBlk0
def cObj0' : Mem := cObj0.update 0 { cBlk0 with exposed := true }

/-- **GNU `c += a` on a never-written `unsigned char c` steps from the
picked byte** (`Red.intPtrAdd`, whose read is `Mem.LoadV`): picked as 0,
`a + 0` is at 17, which an `unsigned char` holds, and `c` becomes 17
(GNU's `c = (unsigned char)(c + a)`; other picks may put the pointer out
of its object, 6.5.6p8, `intPtrAdd_char_picked_ub`). -/
theorem intPtrAdd_char_pick :
    ∃ m', Red ctxA (.op (.intPtrAddAssign cVar pE 1 .pointerToInt) ucIQT [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 1 .whole)) []])
      cObj (.val (.int 17) [⟨false, 0, 0, 1, false, false, false, .plain⟩, ⟨true, 0, 0, 1, false, false, false, .plain⟩]) m' := by
  apply Exists.intro
  apply Red.intPtrAdd (x := 0) (c := .int 1 false) (al := 1) (b := 0) (off := 0) (m₁ := cObj0) (q' := .blk 0 1 .whole)
    rfl rfl (compoundNC_nil_right _ _)
  · exact .char (.pick (x := 0) (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.indet (by simp) (by simp) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl rfl)
  · exact .blk (blk := cBlk0) rfl rfl rfl (by decide) (by decide) (by decide)
  · show Conv T _ cObj0 .pointerToInt ptrTy.ty ucIQT.ty (.ptr (.blk 0 1 .whole)) cObj0' (.int 17)
    refine .ptrToInt (k := .uchar) (a := BitVec.ofNat 64 (16 + 1)) rfl (by decide) ?_ ?_ ?_
    · exact ⟨_, rfl, rfl⟩
    · exact Mem.PtrToInt.blk (blk := cBlk0) rfl (by decide) (.mk (blk := cBlk0) (.known rfl rfl rfl) rfl)
    · decide
  · exact .mk (m := cObj0') (blk := { cBlk0 with exposed := true })
      (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl
  · unfold WriteClash Touch.Same
    decide
  · intro _ _ h h'; cases h; cases h'
  · exact ⟨_, rfl⟩

/-- `cObj` once `c`'s byte is picked as 2. -/
def cBlk2 : Block := Mem.setBytes cBlk 0 [.int 2]
def cObj2 : Mem := cObj.update 0 cBlk2

def cpaR : RExpr := .op (.intPtrAddAssign cVar pE 1 .pointerToInt) ucIQT [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 1 .whole)) []]

/-- With `c` picked as 2, `a + 2` is at offset 3 of a two-byte object,
beyond even one past its end (6.5.6p8): no step. -/
theorem cpaR_no_step_at2 : ¬ ∃ r' m', Red ctxA cpaR cObj2 r' m' := by
  have hg : Mem.getBytes cBlk2 0 (Chunk.int 1 false).size = [.int 2] := by
    simp [Mem.getBytes, cBlk2, Mem.setBytes, Chunk.size]
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ hacc _ hl hpa =>
    have : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) cVar.ty = some (.int 1 false, 1) := rfl
    rw [this] at hacc; cases hacc
    have hx : ∀ {b off m₁ v}, cObj2.Load (.int 1 false) 1 (.blk 0 0 .whole) b off m₁ v → m₁ = cObj2 ∧ v = .int 2 := by
      intro b off m₁ v hl
      cases hl with
      | mk hr hb hd =>
        cases hr
        simp only [cObj2, Mem.update, cObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        cases hd with
        | int he hi =>
          rw [hg] at he hi
          cases he with
          | other _ he => cases he; simp [Mem.intBytes, Mem.intByte] at hi; subst hi; exact ⟨rfl, by decide⟩
        | indet _ _ he hi =>
          rw [hg] at he hi
          cases he with
          | other _ he => cases he; simp [Mem.intBytes, Mem.intByte] at hi
    cases hl with
    | other hc _ => exact absurd rfl (hc false)
    | wide hw => simp [Chunk.wide] at hw
    | char hc =>
      cases hc with
      | pick hl _ _ _ => cases (hx hl).2
      | load hl _ =>
        obtain ⟨rfl, hv⟩ := hx hl
        cases hv
        cases hpa with
        | blk hb _ _ _ _ hle =>
          simp only [cObj2, Mem.update, cObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
          simp [cBlk2, Mem.setBytes, cBlk, blk0] at hle

/-- **...so the GNU `c += a` is undefined on the original memory**
(`RedUB.picked`): the execution that picks 2 has no step. -/
theorem intPtrAdd_char_picked_ub : RedUB ctxA cpaR cObj :=
  .picked (xs := [2]) .refl ⟨_, _, .int 1 false, 1, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)⟩
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ⟨by simp [RExpr.done], rfl, rfl, ⟨_, rfl⟩, .inl rfl, _, rfl, fun _ h => by cases h⟩
    cpaR_no_step_at2

/-- `long i = 1; i += g(i = 1);` with `g` returning an `int *` to offset
8 of the object: the argument's write of `i` was settled by the call
(`Touch.byCall`), so it comes before the call's body and before the read
of `i` that `+=` makes (6.5.2.2p10, 6.5.16.2p3). The compound assignment
is defined, and `i` becomes 4108. -/
theorem intPtrAdd_after_call :
    ∃ m', Red ctxA (.op (.intPtrAddAssign lVar pE 4 .pointerToInt) longQT
        [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 8 .whole)) [⟨true, 0, 0, 8, true, true, false, .plain⟩]])
      lObj (.val (.int 4108) [⟨true, 0, 0, 8, true, true, false, .plain⟩, ⟨false, 0, 0, 8, false, false, false, .plain⟩,
        ⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' := by
  apply Exists.intro
  apply Red.intPtrAdd (x := 1) (c := .int 8 true) (al := 8) (b := 0) (off := 0) (m₁ := lObj) (q' := .blk 0 12 .whole)
    rfl rfl ⟨noConflict_nil_left _, by rintro ⟨x, -, y, hy, -⟩; simp at hy⟩
  · exact .ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
      (.int (ints := [1, 0, 0, 0, 0, 0, 0, 0]) (by exact exposeInts _ [1, 0, 0, 0, 0, 0, 0, 0]) rfl)) (by simp)
  · exact .blk rfl rfl rfl (by decide) (by decide) (by decide)
  · show Conv T _ lObj .pointerToInt ptrTy.ty longQT.ty (.ptr (.blk 0 12 .whole)) lObj' (.int 4108)
    refine .ptrToInt (k := .long) (a := BitVec.ofNat 64 (4096 + 12)) rfl (by decide) ?_ ?_ ?_
    · exact ⟨_, rfl, rfl⟩
    · exact Mem.PtrToInt.blk (blk := lBlk) rfl (by decide) (.mk (blk := lBlk) (.known rfl rfl rfl) rfl)
    · decide
  · exact .mk (m := lObj') (blk := { lBlk with exposed := true })
      (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl (by writable_bytes) rfl
  · unfold WriteClash Touch.Same
    decide
  · intro _ _ h h'; cases h; cases h'
  · exact ⟨_, rfl⟩

/-- `long i = 1; i += p;` with `p` an `int *` one past the end of the
16-byte object: `p + 1` is out of bounds, which is undefined (C11
6.5.6p8), so the node, in the slice, has no step. -/
theorem intPtrAdd_oob_ub :
    NodeInSlice T #[] (.intPtrAddAssign lVar pE 4 .pointerToInt) longQT ∧
      ¬ ∃ r' m', Red ctxA (.op (.intPtrAddAssign lVar pE 4 .pointerToInt) longQT
        [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 16 .whole)) []]) lObj r' m' := by
  refine ⟨⟨rfl, rfl, ⟨_, rfl⟩, .inl rfl, _, rfl, fun _ h => by cases h⟩, ?_⟩
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ hacc _ hl hpa =>
    cases hacc
    cases hl with
    | wide _ _ _ hp _ =>
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        simp only [lObj, mem1] at hb
        split at hb
        · cases hb; simp only [lBlk] at hu; split at hu <;> cases hu
        · cases hb
    | other _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb' =>
        simp only [lObj, mem1] at hb' hb; cases hb; cases hb'
        generalize hv : Val.int _ = v at hd
        have hbs : ∀ m'' : Mem, Mem.intBytes m'' (Mem.getBytes lBlk 0 8) = some [1, 0, 0, 0, 0, 0, 0, 0] := fun _ => rfl
        cases hd with
        | int he hi =>
          cases (hbs _).symm.trans hi
          cases exposeFrags_noFrag he rfl
          cases hv
          cases hpa with
          | blk hb₁ _ _ _ _ hle =>
            simp only [lObj, mem1, Mem.commit] at hb₁; cases hb₁
            revert hle; decide
        | indet _ _ _ hi => cases (hbs _).symm.trans hi

/-- An `int` holding 1 in a 16-byte object at `0x80000000`. -/
def hBlk : Block := { blk0 (fxInts 4) 16 8 (.object true) .unit (some 0x80000000) true with
  contents := fun i => if i = 0 then .int 1 else .int 0 }

def hObj : Mem := mem1 hBlk

def iVar : Ast.Expr := .mk (.var (.local "i")) intTy .lvalue default

/-- `int i = 1; i += p;` with `p` an `int *` to offset 8 of the object at
`0x80000000`: `p + 1` is in bounds, but its address is above `INT_MAX`,
so the conversion back to `int` (`pointerToInt`, as for `(int)(p + i)`)
has no result, and the node, in the slice, has no step: undefined
(6.3.2.3p6) *(choice: GCC keeps the address's low bits)*. -/
theorem intPtrAdd_int_high_ub :
    NodeInSlice T #[] (.intPtrAddAssign iVar pE 4 .pointerToInt) intTy ∧
      ¬ ∃ r' m', Red ctxA (.op (.intPtrAddAssign iVar pE 4 .pointerToInt) intTy
        [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 8 .whole)) []]) hObj r' m' := by
  refine ⟨⟨rfl, rfl, ⟨_, rfl⟩, .inl rfl, _, rfl, fun _ h => by cases h⟩, ?_⟩
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ hacc _ hl hpa hc =>
    cases hacc
    cases hl with
    | wide _ _ _ hp _ =>
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        simp only [hObj, mem1] at hb
        split at hb
        · cases hb; simp only [hBlk] at hu; split at hu <;> cases hu
        · cases hb
    | other _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb' =>
        simp only [hObj, mem1] at hb' hb; cases hb; cases hb'
        generalize hv : Val.int _ = v at hd
        have hbs : ∀ m'' : Mem, Mem.intBytes m'' (Mem.getBytes hBlk 0 4) = some [1, 0, 0, 0] := fun _ => rfl
        cases hd with
        | int he hi =>
          cases (hbs _).symm.trans hi
          cases exposeFrags_noFrag he rfl
          cases hv
          cases hpa with
          | blk hb₁ =>
            simp only [hObj, mem1, Mem.commit] at hb₁; cases hb₁
            cases hc with
            | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
            | ptrToBool hdst => cases hdst
            | ptrToInt hdst _ _ hpi hrange =>
              cases hdst
              cases hpi with
              | blk hb₂ _ he =>
                cases he with
                | mk hrev =>
                  cases hrev with
                  | known hb₃ _ ha =>
                    simp only [hObj, mem1, Mem.commitAdd, Mem.commit] at hb₃; simp at hb₃; subst hb₃
                    simp only [hBlk, blk0] at ha; cases ha
                    revert hrange; decide
                  | fresh hb₃ _ ha =>
                    simp only [hObj, mem1, Mem.commitAdd, Mem.commit] at hb₃; simp at hb₃; subst hb₃
                    cases ha
            | fltToInt hk => simp at hk
            | fltToFlt hk => simp at hk
            | fltToWide hk => simp at hk
            | fltToCplx hk | cplxToCplx hk | cplxToFlt hk | cplxToInt hk | cplxToWide hk => simp at hk
        | indet _ _ _ hi => cases (hbs _).symm.trans hi

/-- `i += (i = 0, p)`: the right operand's write of `i` is settled by its
comma, but the read of `i` that `+=` makes is unsequenced with it (C11
6.5p2): no step. -/
theorem intPtrAdd_read_conflict_ub (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (.intPtrAddAssign lVar pE 4 .pointerToInt) longQT
      [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 8 .whole)) [⟨true, 0, 0, 8, true, false, false, .plain⟩]]) lObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ hacc hnc hl =>
    cases hacc
    cases hl with
    | wide _ _ _ hp _ =>
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        simp only [lObj, mem1] at hb
        split at hb
        · cases hb; simp only [lBlk] at hu; split at hu <;> cases hu
        · cases hb
    | other _ hl =>
    cases hl with
    | mk hr =>
      cases hr with
      | blk hb' =>
        simp only [lObj, mem1] at hb'; cases hb'
        exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-! ### The kind of a read-modify-write's accesses

The read-modify-write rules this section is about take the kind of
their touches of the lvalue from `touchKind`: `Red.intPtrAdd`, and the
pointer read-modify-writes `Red.ptrCompound` and `Red.ptrIncDec`, with
their variable-length forms `Red.vmPtrCompound` and `Red.vmPtrIncDec`
and the four `VolRMW` pointer rules. (So do the scalar loads and stores
through a source lvalue, and the `nullptr_t` load and store, which
choose their chunk themselves; the bit-field rules use `bfTouch`, and a
compound literal's initializing store, `Red.litStore`, its own kind.)
In frontend output these rules' lvalue is never a part of a complex
object (a part has a floating type, and these rules access an integer
or a pointer), so these are constructed ASTs: a part lvalue annotated
with an integer type. -/

/-- `__real__ z`, annotated `long`: a part lvalue (`isPartLv`). -/
def partL : Ast.Expr :=
  .mk (.complexPart false (.mk (.var (.local "z")) (.mk (.complex .double) {} none) .lvalue default))
    longQT .lvalue default

theorem partL_part : touchKind (.int 8 true) partL = .part ∧ touchKind .ptr partL = .part := ⟨rfl, rfl⟩

/-- The footprint of `partL += p` at offset 0 of `lObj`: a `part` read
and a `part` write. -/
def partFp : Footprint :=
  [⟨false, 0, 0, 8, false, false, true, .part⟩, ⟨true, 0, 0, 8, false, false, true, .part⟩]

/-- `partL += p` as `intPtrAdd_long`'s `i += p`: the value 4108, and
`part` touches. -/
theorem partL_step :
    ∃ m', Red ctxA (.op (.intPtrAddAssign partL pE 4 .pointerToInt) longQT [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 8 .whole)) []])
      lObj (.val (.int 4108) partFp) m' := by
  apply Exists.intro
  apply Red.intPtrAdd (x := 1) (c := .int 8 true) (al := 8) (b := 0) (off := 0) (m₁ := lObj) (q' := .blk 0 12 .whole)
    rfl rfl (compoundNC_nil_right _ _)
  · exact .ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl
      (.int (ints := [1, 0, 0, 0, 0, 0, 0, 0]) (by exact exposeInts _ [1, 0, 0, 0, 0, 0, 0, 0]) rfl)) (by simp)
  · exact .blk rfl rfl rfl (by decide) (by decide) (by decide)
  · show Conv T _ lObj .pointerToInt ptrTy.ty longQT.ty (.ptr (.blk 0 12 .whole)) lObj' (.int 4108)
    refine .ptrToInt (k := .long) (a := BitVec.ofNat 64 (4096 + 12)) rfl (by decide) ?_ ?_ ?_
    · exact ⟨_, rfl, rfl⟩
    · exact Mem.PtrToInt.blk (blk := lBlk) rfl (by decide) (.mk (blk := lBlk) (.known rfl rfl rfl) rfl)
    · decide
  · exact .mk (m := lObj') (blk := { lBlk with exposed := true })
      (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl (by writable_bytes) rfl
  · unfold WriteClash Touch.Same
    decide
  · intro _ _ h h'; cases h; cases h'
  · exact ⟨_, rfl⟩

/-- A write of the whole 16-byte object at offset 0 (`z = w`, for a
`double _Complex z` there). -/
def wholeW : Touch := ⟨true, 0, 0, 16, false, false, false, .whole⟩

/-- Every step of `partL += p` to a value leaves its read and write of
`partL` as `part` touches at the designator. So an integer addition
whose left operand's footprint holds an unsequenced write of the whole
object (as in `((z = w) != 0) + (partL += p)`: the `!=` result is an
`int`, 6.5.9p3, and the usual arithmetic conversions make both addition
operands `long`, 6.5.6p4 and 6.3.1.8p1, as the `.signed 64` redex has
it) has no step (C17 6.5p2). -/
theorem intPtrAdd_part_conflict_ub {q : Ptr} {m m' m₂ : Mem} {v : Val} {fp : Footprint}
    (h : Red ctxA (.op (.intPtrAddAssign partL pE 4 .pointerToInt) longQT
      [.loc (.blk 0 0 .whole) [], .val (.ptr q) []]) m (.val v fp) m') (a b : Ast.Expr) (w : Int) :
    ¬ ∃ r' m'', Red ctxA (.op (.arith .add (.signed 64) a b false) longQT
      [.val (.int w) [wholeW], .val v fp]) m₂ r' m'' := by
  have hfp : ∃ r₁ r₂, fp = [⟨false, 0, 0, 8, false, false, r₁, .part⟩, ⟨true, 0, 0, 8, false, false, r₂, .part⟩] := by
    cases h with
    | intPtrAdd _ hacc _ hl =>
      cases hacc
      obtain ⟨_, _, hl⟩ := hl.toLoad
      cases hl with
      | mk hr =>
        cases hr with
        | blk => exact ⟨_, _, rfl⟩
  obtain ⟨r₁, r₂, rfl⟩ := hfp
  rintro ⟨r', m'', h'⟩
  have hc : Conflict [wholeW]
      [⟨false, 0, 0, 8, false, false, r₁, .part⟩, ⟨true, 0, 0, 8, false, false, r₂, .part⟩] :=
    ⟨_, List.mem_singleton_self _, _, List.mem_cons_self, by unfold Touch.Same wholeW; simp [TouchKind.isOpaque], by simp [wholeW]⟩
  cases h' with
  | arith _ hnc => exact hnc 0 1 _ _ (by decide) rfl rfl hc
  | farith hk => simp [arithFltOf] at hk
  | _ => first | contradiction | (rename_i hi; exact absurd (List.mem_of_getElem? hi) (by simp)) | simp_all

/-- The control: with the write sequenced before (`(z = w, partL +=
p)`), the comma's first step settles the left operand's footprint and
starts the right operand, and once that has stepped to `partL_step`'s
value, the comma's value is that value, with both footprints and no
conflict check (C17 6.5.17p2). -/
theorem intPtrAdd_part_comma (a b : Ast.Expr) (w : Int) (m : Mem) :
    Red ctxA (.op (.comma a b) longQT [.val (.int w) [wholeW]]) m
        (.seqd (.comma a b) longQT (Footprint.settle [wholeW]) (.src b)) m ∧
      Red ctxA (.seqd (.comma a b) longQT (Footprint.settle [wholeW]) (.val (.int 4108) partFp)) m
        (.val (.int 4108) (Footprint.settle [wholeW] ++ partFp ++ [])) m :=
  ⟨.commaL rfl, .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)⟩

/-- `long i = 0; i += &g;` with `g` a function: GNU arithmetic on a
function pointer (as if of size 1), which the semantics does not model,
so the node is outside the slice (stuck, not undefined), unlike `i += p`
for an object pointer `p`. -/
theorem intPtrAdd_funPtr_out :
    ¬ NodeInSlice T #[] (.intPtrAddAssign lVar (.mk (.var (.global "g"))
        (.mk (.pointer (.mk (.function ⟨longQT, [], false, true⟩) {} none)) {} none) .rvalue default) 1 .pointerToInt)
      longQT ∧ NodeInSlice T #[] (.intPtrAddAssign lVar pE 4 .pointerToInt) longQT := by
  refine ⟨?_, ⟨rfl, rfl, ⟨_, rfl⟩, .inl rfl, _, rfl, fun _ h => by cases h⟩⟩
  rintro ⟨-, -, -, -, q, hq, hf⟩
  cases hq
  exact hf _ rfl

/-- `long i = 0; i += (void (*)(void))a;` with `a` an array: the
operand's value keeps the array's provenance, but its type is a function
pointer, so `Red.intPtrAdd` has no step either (GNU's function-pointer
arithmetic is not modelled, whatever the provenance). -/
theorem intPtrAdd_funPtr_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red ctxA (.op (.intPtrAddAssign lVar (.mk (.var (.global "g"))
        (.mk (.pointer (.mk (.function ⟨longQT, [], false, true⟩) {} none)) {} none) .rvalue default) 1 .pointerToInt)
      longQT [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 0 .whole)) []]) lObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ _ _ _ _ _ _ _ hf => exact hf _ _ rfl rfl

/-- `b += p` with `b` dead is undefined (the read of `b`): the node is in
the slice and has no step. -/
theorem intPtrAdd_dead_ub (p : Ptr) :
    NodeInSlice T #[] ipaN boolQT ∧ ¬ ∃ r' m', Red ctxA (ipaR p) deadObj r' m' := by
  refine ⟨⟨rfl, rfl, ⟨_, rfl⟩, .inr rfl, _, rfl, fun _ h => by cases h⟩, ?_⟩
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ _ _ hl =>
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr =>
      cases hr with
      | blk hb ha => simp only [deadObj, mem1] at hb; cases hb; cases ha

/-! ### A declaration reached again -/

def xVar : LocalVar := { name := "x", source := "x", type := intTy, align := 4, loc := default }

/-- An activation with the local `x` at block 0. -/
def actX : Act :=
  { actA with body := { addBody with locals := #[xVar] }, locals := fun y => if y = "x" then some 0 else none }

/-- `int x;` reached again (by a backward `goto`) makes `x` indeterminate
(C11 6.8p3: the value is indeterminate each time the declaration is
reached): its bytes become indeterminate. -/
theorem init_indet (E : EnvSpec) (k : Cont) (stk : List Frame) :
    Step L2 E log (.stmt (.init "x" #[]) k actX stk intObj) none
      (.stmt .null k actX stk (intObj.update 0 (Mem.setBytes (blk0 (fxInts 2) 8 4 (.object true) .unit none false) 0
        (List.replicate 4 .undef)))) :=
  .initIndet rfl rfl rfl rfl rfl (by decide)

/-- A declaration with an initialiser reached again does not reset its
object (6.8p3: only an object without an initialiser becomes
indeterminate): `int x = again ? x + 1 : 10;` has only the step that
starts its stores, with the memory unchanged, so the initialiser reads
`x`'s current value. -/
theorem init_with_initialiser_kept (e : Ast.Expr) (E : EnvSpec) (k : Cont) (stk : List Frame)
    (ev : Option Event) (s : State) :
    Step L2 E log (.stmt (.init "x" #[.store #[] e]) k actX stk intObj) ev s →
      s = .stmt .null (.initRest 0 intTy [.store #[] e] k) actX stk intObj := by
  intro h
  cases h with
  | initS h1 h2 _ =>
    rw [show actX.locals "x" = some 0 from rfl] at h1
    rw [show actX.localVar "x" = some xVar from rfl] at h2
    cases h1; cases h2; rfl
  | initAgg _ h2 hc =>
    rw [show actX.localVar "x" = some xVar from rfl] at h2
    cases h2; cases hc

/-! ### GNU range designators -/

/-- The frontend's temporary of a range designator. -/
def rVar : LocalVar := { name := "__range.0", source := "", type := intTy, align := 4, loc := default }

def actR : Act :=
  { actA with body := { addBody with locals := #[rVar] }, locals := fun y => if y = "__range.0" then some 1 else none }

def rLv : Ast.Expr := .mk (.var (.local "__range.0")) intTy .lvalue default

/-- `__range.0 = 5`, the step that sets the temporary. -/
def rSet : Ast.Expr := .mk (.assign rLv (ex (.intConst 5))) intTy .rvalue default

/-- `__range.0`, read. -/
def rGet : Ast.Expr := .mk (.conv .lvalue rLv false false []) intTy .rvalue default

/-- `int a[4] = { [0 ... 1] = f() }`, as the frontend gives it: `a[0]`
from the temporary's assignment, `a[1]` from the temporary. -/
def rSteps : List InitStep := [.store #[.element 0] rSet, .store #[.element 1] rGet]

theorem rVar_temp : isRangeTempVar rVar = true := by
  decide +kernel

/-- The step that sets the temporary may run first. -/
theorem range_temp_first (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest 0 tableTy rSteps k) actR stk m) none
      (.expr (.src rSet) (.init 0 0 intTy) (.initRest 0 tableTy [.store #[.element 1] rGet] k) actR stk m) :=
  .initStore rfl (fun _ h => nomatch h)

/-- A step that reads the temporary may not run before the one that sets
it: GCC evaluates the value once, before its stores, and the writes are
in list order (C17 6.7.9p19). -/
theorem range_temp_order (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) :
    ¬ Step L2 E log (.stmt .null (.initRest 0 tableTy rSteps k) actR stk m) none
      (.expr (.src rGet) (.init 0 4 intTy) (.initRest 0 tableTy [.store #[.element 0] rSet] k) actR stk m) := by
  intro h
  generalize hs : State.expr (.src rGet) (.init 0 4 intTy) (.initRest 0 tableTy [.store #[.element 0] rSet] k) actR
    stk m = s' at h
  cases h with
  | initStore => cases hs
  | _ => cases hs

/-- **Nor is the reading value evaluated early** while the assigning
store is pending (`RangeTemp`, `Step.initEarly`): from the range's two
steps, the only step evaluates the temporary's assignment for its write. -/
theorem range_temp_no_early (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (l : Option Event) (s : State)
    (h : Step L2 E log (.stmt .null (.initRest 0 tableTy rSteps k) actR stk m) l s) :
    s = .expr (.src rSet) (.init 0 0 intTy) (.initRest 0 tableTy [.store #[.element 1] rGet] k) actR stk m := by
  unfold rSteps at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, tableTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L2.target (L2.comps actR.unit) (L2.enums actR.unit) tableTy [.element 0] = some (0, intTy))
    rfl
  | initEarly _ _ hr => exact (hr ⟨0, _, "__range.0", _, _, _, _, _, _, _, rfl, by simp⟩).elim

/-- A second range's temporary, at block 2. -/
def rVar1 : LocalVar := { name := "__range.1", source := "", type := intTy, align := 4, loc := default }

def actR2 : Act :=
  { actA with body := { addBody with locals := #[rVar, rVar1] }, locals := fun y =>
      if y = "__range.0" then some 1 else if y = "__range.1" then some 2 else none }

def rLv1 : Ast.Expr := .mk (.var (.local "__range.1")) intTy .lvalue default

def rSet1 : Ast.Expr := .mk (.assign rLv1 (ex (.intConst 6))) intTy .rvalue default

def rGet1 : Ast.Expr := .mk (.conv .lvalue rLv1 false false []) intTy .rvalue default

/-- `int a[4] = { [0 ... 1] = f(), [2 ... 3] = g() }`: two ranges, each
with its own temporary. -/
def rSteps2 : List InitStep :=
  [.store #[.element 0] rSet, .store #[.element 1] rGet, .store #[.element 2] rSet1, .store #[.element 3] rGet1]

/-- Nor does the second range's assigning store run before the stores of
the first: the steps are taken in list order (C17 6.7.9p19), and no
value is evaluated early while a store that assigns a range's temporary
is pending (`RangeTemp`, `Step.initEarly`). -/
theorem range_temps_in_order (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (l : Option Event) (s : State)
    (h : Step L2 E log (.stmt .null (.initRest 0 tableTy rSteps2 k) actR2 stk m) l s) :
    s = .expr (.src rSet) (.init 0 0 intTy) (.initRest 0 tableTy (rSteps2.drop 1) k) actR2 stk m := by
  unfold rSteps2 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, tableTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L2.target (L2.comps actR2.unit) (L2.enums actR2.unit) tableTy [.element 0] = some (0, intTy))
    rfl
  | initEarly _ _ hr => exact (hr ⟨0, _, "__range.0", _, _, _, _, _, _, _, rfl, by simp⟩).elim

/-! ### `#pragma` -/

/-- A pragma among the statements does nothing (6.10.6). -/
theorem pragma_noop (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt (.pragma ⟨"GCC ivdep", default⟩) k a stk m) none (.stmt .null k a stk m) ∧
      Step L2 E log (.stmt (.pragma ⟨"STDC FP_CONTRACT OFF", default⟩) k a stk m) none (.stmt .null k a stk m) ∧
      Step L2 E log (.stmt (.pragma ⟨"STDC FENV_OTHER ON", default⟩) k a stk m) none (.stmt .null k a stk m) ∧
      Step L2 E log (.stmt (.pragma ⟨"STDC FENV_ACCESSX", default⟩) k a stk m) none (.stmt .null k a stk m) :=
  ⟨.pragmaS (by decide +kernel), .pragmaS (by decide +kernel), .pragmaS (by decide +kernel),
    .pragmaS (by decide +kernel)⟩

/-- `#pragma STDC FENV_ACCESS ON` has no step: the floating-point
environment is not modelled, so a body reaching it is outside the
semantics (stuck), as are C23's `FENV_ROUND` pragmas. -/
theorem pragma_fenv_stuck (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) (s : State)
    (l : Option Event) (t : String)
    (ht : t = "STDC FENV_ACCESS ON" ∨ t = "STDC FENV_ROUND FE_UPWARD" ∨ t = "STDC FENV_DEC_ROUND FE_DEC_UPWARD" ∨
      t = "STDC\tFENV_ACCESS  ON") :
    ¬ Step L2 E log (.stmt (.pragma ⟨t, default⟩) k a stk m) l s := by
  intro h
  cases h with
  | pragmaS hp => rcases ht with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide +kernel)

/-! ### Returning from a `_Noreturn` function -/

/-- `_Noreturn void f(void) { return; }`: the return is undefined (C11
6.7.4p8), whatever the caller. -/
theorem noreturn_ret_ub (E : EnvSpec) (v : Val) (k : Cont) (stk : List Frame) (m : Mem) :
    Step L2 E log (.ret v k { actA with fn := { actA.fn with noreturn := true } } stk m) none .wrong :=
  .retNoreturnUB (.inl rfl)

/-- `f` defined in one unit, declared `_Noreturn` in another. -/
def fNr : FunctionDecl := fd "f" .external .external (some mainRet0)

def unitNr1 : Program := { unitA with functions := #[fNr] }

def unitNr2 : Program := { unitA with functions := #[{ fd "f" .external .none none with noreturn := true }] }

def LNr : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitNr1, unitNr2] }

/-- A return from `f` is undefined when another unit declares it
`_Noreturn` (C11 6.7.4p8, the same function by 6.2.2p2), though its
definition is not so declared; not for a function with internal
linkage of the same name. -/
theorem noreturn_cross_unit (E : EnvSpec) (v : Val) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LNr E log (.ret v k (Act.start 0 fNr mainRet0) stk m) none .wrong ∧
      ¬ LNr.NoreturnFn { fNr with linkage := .internal } := by
  refine ⟨.retNoreturnUB (.inr ⟨rfl, by decide⟩), ?_⟩
  rintro (h | ⟨h, -⟩) <;> cases h

/-- A unit declaring `_Noreturn int stop(void);`, defined by no unit. -/
def LStop : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitA with functions := #[{ fd "stop" .external .none none with noreturn := true }] }] }

def stopFrame : Frame := .pending "stop" [] [] intTy (.hole []) .discard .stop actA

/-- A return from the external `stop`, which its contract allows, is
undefined (C11 6.7.4p8), after its event; it is not under `L2`, whose
units do not declare `stop`. -/
theorem noreturn_ext_ret_ub (m : Mem) (hbr : ¬ RetBreach log m) :
    Step LStop EnvSpec.any log (.wait [stopFrame] m) (some (.extRet (some (.mk 32 0)) [])) .wrong ∧
      ¬ ∃ d ∈ L2.funDecls ⟨none, "stop"⟩, d.2.noreturn = true :=
  ⟨.extRetNoreturnUB trivial .nil (OfAbiRet.val (OfAbi.int (n := 4) (v := 0) (by decide) rfl rfl)) (by decide +kernel) hbr,
    by decide +kernel⟩

/-- A response that is no return of an `int` (no result) fails
`RetShape`: no step takes it, neither `extRet` nor `envBad`, so it is no
undefined behaviour of the units. The theorem checks only that it has no
step to `.wrong`; that it has none to `.envWrong` either is not checked
here. -/
theorem noreturn_ext_bad_ret (m : Mem) :
    ¬ Step LStop EnvSpec.any log (.wait [stopFrame] m) (some (.extRet none [])) .wrong := by
  intro h
  cases h with
  | extRetNoreturnUB _ _ ho =>
    cases ho
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn ⟨_, .nil⟩

end VerifiedCC.C.SemTestsSmallGaps
