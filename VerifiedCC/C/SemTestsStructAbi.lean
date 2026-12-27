/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsStructs
import VerifiedCC.C.SemTestsR1
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.SemTestsCallInMem

/-!
# Regression tests of the C semantics: structures and unions as values

Milestone 4, the ABI step (docs/C-SEMANTICS.md, *Structures and unions
as values*). Like `SemTests.lean`, these import only the definitions, and
`scripts/mutation_check.py` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *Milestone 4, structures and unions as
values*):

* lvalue conversion: `load_agg_bytes` (`Red.loadAgg` reads the object's
  bytes, an indeterminate padding byte included), `load_agg_oob_ub` (the
  whole structure must be in the object), `load_agg_touches` (one
  access per byte), `load_agg_clash` (a pending store in the designator
  to the object, `WriteClash`; a pending bit-field store,
  `load_agg_bf_clash_ub`), `load_agg_bitfield_conflict` (and one read per bit,
  `aggBits`, so it conflicts with a bit-field store);
* assignment: `assign_agg_stores` (`Red.assignAgg` writes the value's
  bytes), `assign_agg_readonly_ub`, `assign_agg_overlap_ub`,
  `assign_agg_exact_ok` and `assign_agg_overlap_comma` (C17 6.5.16.1p3,
  through the comma too), `assign_agg_clash_ub` (the store and an
  unsequenced store to a member, `WriteClash`), `assign_agg_conflict_ub`
  (the operands conflict, `NoConflict`);
* members of values: `member_val_reads` (`Red.memberVal`),
  `member_val_volatile` (a volatile member of a value, with no event),
  `member_val_agg_source` (`Red.memberValAgg`, `memberFp`),
  `member_val_agg_vol` (a member with a volatile part of a value),
  `agg_node_member`, `agg_node_vol_member`, `agg_node_enum_member`
  (`AggNodeIn`);
* the nodes: `agg_node_load`, `agg_node_volatile_member`,
  `load_agg_oob_wrong` (no step is undefined, `Step.exprAggUB`);
* the boundary: `toAbi_agg_indet_any` (an indeterminate byte is any
  byte), `toAbi_agg_defined` (a defined byte is itself),
  `toAbi_agg_ptr_exposes` (a pointer in the bytes exposes its block),
  `toAbi_agg_pad_any` (padding takes unspecified values, `PadStore`),
  `toAbi_agg_size` (as many bytes as the size),
  `extRet_agg_unit_table`, `extRet_agg_step` (an external result read
  with the unit's table, its shape too), `callIn_agg_uncovered` and
  `callIn_agg_reachable` (a callback into a shared function of unit 1
  with a `union u` parameter is outside the ABI relation's domain: its
  event is `callInUncovered`, and no `callIn` there is a violation or a
  step, though its parameter could be bound),
  `ofAbi_agg_size` (as many bytes as the size), `ofAbi_agg_bool_any` (a
  `_Bool` member's byte is not checked), `toAbiRet_missing_agg` (the
  missing value of a structure function: as many bytes as the size);
* padding: `pad_at_padding` (`PadAt`), `pad_store_fills` (`PadStore`: an
  indeterminate padding byte is stored as an unspecified one, C17
  6.2.6.1p6), `pad_store_no_frag` (so is a pointer fragment), `pad_at_md` (padding
after a two-dimensional array member), `pad_at_ldouble` (and after a
`long double` member), `pad_store_enum_incomplete_out` (a member of an
enumerated type with an incomplete table entry or none: not laid out, `LaidOut`), `layoutSize_enum_member`
(a complete one has its compatible type's storage);
* entry and initialisation: `bind_agg_param` (`BindParams.consAgg`
  stores the argument's bytes), `bind_agg_param_ok` (and can),
  `bind_vol_member_param` (a structure with a volatile member is not
  bound: outside the domain), `init_whole_no_zero` (`struct pt s = e;` does not zero `s`
  first, `wholeInit`), `init_agg_value` (`Step.initAggV`);
* a call and return: `echo_round_trip` (`h(t).x` for `struct pt t =
  { 1, 2, 3 };`: binding, `return p;` and the member read composed, the
  result 2).

The structure `struct pt { char c; int x; long y; }` (16 bytes) is entry
0 of `SemTestsStructs.cs`; entry 4 is `struct bc { _Bool b; char c; }`
and entry 5 `union ub { _Bool b; char c; }`; entry 6 is
`struct vs { volatile int v; }`.
-/

namespace VerifiedCC.C.SemTestsStructAbi

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy blk0 mem1 fixTy fxArr fxQ fxLong)
open VerifiedCC.C.SemTestsStructs (charTy longTy ptComp ptTy cs)
open VerifiedCC.C.SemTestsR1 (aligned_of)

def boolTy : QualType := .mk (.int .bool) {} none
def vintTy : QualType := .mk (.int .int) { volatile := true } none

def bcComp : Composite :=
  { tag := some "bc", isUnion := false,
    members := #[{ name := some "b", type := boolTy, offset := 0, align := 1 },
      { name := some "c", type := charTy, offset := 1, align := 1 }],
    size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def ubComp : Composite :=
  { tag := some "ub", isUnion := true,
    members := #[{ name := some "b", type := boolTy, offset := 0, align := 1 },
      { name := some "c", type := charTy, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def vsComp : Composite :=
  { tag := some "vs", isUnion := false,
    members := #[{ name := some "v", type := vintTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct a { int x; int y; }` and `struct b { struct a s; int t; }`. -/
def aComp : Composite :=
  { tag := some "a", isUnion := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 },
      { name := some "y", type := intTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def bComp : Composite :=
  { tag := some "b", isUnion := false,
    members := #[{ name := some "s", type := .mk (.composite 7) {} none, offset := 0, align := 4 },
      { name := some "t", type := intTy, offset := 8, align := 4 }],
    size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct md { int a[1][1]; char c; }`: 8 bytes, 5 to 7 padding. -/
def mdArrTy : QualType := .mk (.array (.mk (.array intTy (.fixed 1)) {} none) (.fixed 1)) {} none

def mdComp : Composite :=
  { tag := some "md", isUnion := false,
    members := #[{ name := some "a", type := mdArrTy, offset := 0, align := 4 },
      { name := some "c", type := charTy, offset := 4, align := 1 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct ld { long double x; char c; }`: bytes 17 to 31 are tail
padding. -/
def ldComp : Composite :=
  { tag := some "ld", isUnion := false,
    members := #[{ name := some "x", type := .mk (.float .longDouble) {} none, offset := 0, align := 16 },
      { name := some "c", type := charTy, offset := 16, align := 1 }],
    size := 32, align := 16, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct e { enum E e; char c; }`: an enumerated member, whose size is
the enum table's. -/
def eComp : Composite :=
  { tag := some "e", isUnion := false,
    members := #[{ name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 },
      { name := some "c", type := charTy, offset := 4, align := 1 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct w { unsigned b : 1; }`: a four-byte storage unit whose bit
is in byte 0; bytes 1 to 3 are padding. -/
def uintTy : QualType := .mk (.int .uint) {} none

def bf1 : Option BitFieldLayout := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 1, «signed» := false }

def wMb : Member := { name := some "b", type := uintTy, offset := 0, bitField := bf1, align := 4 }

def wComp : Composite :=
  { tag := some "w", isUnion := false,
    members := #[wMb],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def cs2 : Array Composite := cs ++ #[bcComp, ubComp, vsComp, aComp, bComp, mdComp, ldComp, eComp, wComp]

/-- A complete enum table whose entry 0 is `enum E { A }`, compatible with
`unsigned int`: since E2a the enumerated members below have that type's
access (`chunkOf`). -/
def esE : Array EnumInfo :=
  #[{ tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }]

def vsTy : QualType := .mk (.composite 6) {} none

def P : Program where
  target := "x86_64-linux"
  composites := cs2
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P] }

def X : Ctx := { L, act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

def lv (ty : QualType) : Ast.Expr := .mk (.var (.local "s")) ty .lvalue default

/-- The lvalue conversion of `s` of type `ty`. -/
def rd (ty : QualType) : Ast.Expr := .mk (.conv .lvalue (lv ty) false false []) ty .rvalue default

/-- The `char[size]` (`const` for a read-only block): the default
declared type of the fixtures' blocks, for storage of a whole number of
bytes that no test names as an object of a structure type (the bounds
and alignment tests, and the memory of tests that read none). -/
def bytesTy (size : Nat) (kind : BlockKind) : DeclTy :=
  fixTy (fxArr (fxQ .char { const := kind == .object false }) size)

/-- One block of `size` bytes, aligned to 8, of declared type `ty`,
holding `byte` everywhere but `undef` at offset 1 (the padding after
`pt.c`). -/
def objWith (size : Nat) (kind : BlockKind) (byte : AByte) (ty : DeclTy := bytesTy size kind) : Block :=
  { blk0 ty size 8 kind .unit none false byte with
    contents := fun i => if i = 1 then .undef else byte }

def mObj (size : Nat) (kind : BlockKind := .object true) (ty : DeclTy := bytesTy size kind) : Mem :=
  mem1 (objWith size kind (.int 7) ty)

/-- `struct pt`, `const` for a read-only block. -/
def ptQ (kind : BlockKind) : QualType := .mk (.composite 0) { const := kind == .object false } none

/-- The block of a `struct pt` object (`s`, `t`) of `L`'s unit 0: 16
bytes, its padding byte 1 indeterminate. -/
def mPt (kind : BlockKind := .object true) : Mem := mObj 16 kind (L.declTy 0 (ptQ kind))

/-- The block of a `struct pt [2]`: 32 bytes, for the tests that also
use the bytes past the first element. -/
def mPt2 (kind : BlockKind := .object true) : Mem := mObj 32 kind (L.declTy 0 (fxArr (ptQ kind) 2))

def ones : List AByte := List.replicate 16 (.int 1)

/-- The 16 bytes of the `struct pt` of `mPt`: 7, an indeterminate
padding byte, then 7s. -/
def ptBytes : List AByte := Mem.getBytes (objWith 16 (.object true) (.int 7) (L.declTy 0 (ptQ (.object true)))) 0 16

theorem novol_scalar {cs : Array Composite} {q : QualType} (hq : q.quals.volatile = false)
    (ht : ∀ c, q.ty ≠ .composite c) (ha : ∀ e n, q.ty ≠ .array e n) : ¬ VolIn cs q := by
  intro h
  cases h with
  | here h => simp_all
  | elem h => exact ha _ _ h
  | member h => exact ht _ h

/-- A non-volatile scalar (no structure, union or array) member type. -/
def noVolLeaf : QualType → Bool
  | .mk (.composite _) _ _ => false
  | .mk (.array _ _) _ _ => false
  | .mk _ q _ => !q.volatile

theorem noVolLeaf_novol {cs : Array Composite} {q : QualType} (h : noVolLeaf q = true) : ¬ VolIn cs q := by
  rcases q with ⟨t, qs, n⟩
  cases t <;> simp [noVolLeaf] at h <;>
    exact novol_scalar (cs := cs) (q := ⟨_, qs, n⟩) h (fun _ h => by cases h) (fun _ _ h => by cases h)

/-- A structure or union of non-volatile scalar members has no volatile
part. -/
theorem novol_flat {cs : Array Composite} {c : CompositeId} {d : Composite} (hd : cs[c]? = some d)
    (hm : d.members.toList.all (fun mb => noVolLeaf mb.type) = true) {q : QualType} (hq : q.quals.volatile = false)
    (ht : q.ty = .composite c) : ¬ VolIn cs q := by
  intro h
  cases h with
  | here h => simp_all
  | elem h => rw [ht] at h; cases h
  | member h hmo hv _ =>
    rw [ht] at h; cases h
    simp only [memberOf, hd] at hmo
    have hmem : _ ∈ d.members.toList := List.mem_of_getElem? (by simpa using hmo)
    exact noVolLeaf_novol (List.all_eq_true.1 hm _ hmem) hv

/-- `struct pt` has no volatile part. -/
theorem pt_novol : ¬ VolIn cs2 ptTy := by
  intro h
  cases h with
  | here h => exact absurd h (by decide)
  | elem h => cases h
  | member h hm hv _ =>
    rename_i c i mb _
    cases h
    rcases i with _ | _ | _ | i <;> simp [memberOf, cs2, cs, ptComp] at hm <;> subst hm <;>
      exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv

theorem al8 {ty : DeclTy} (size : Nat) (kind : BlockKind) (al : Nat) (h : al ∣ 8) :
    Mem.Aligned (mem1 (objWith size kind (.int 7) ty)) (.blk 0 0 .whole) al :=
  aligned_of _ _ _ 0 al rfl h (Nat.dvd_zero al)

/-- A type that is no structure, union or fixed-length array. -/
def leafTy : CType → Bool
  | .composite _ => false
  | .array _ (.fixed _) => false
  | _ => true

/-- A structure or union whose members are all sized leaves is laid out. -/
theorem laidOut_flat {cs' : Array Composite} {es' : Array EnumInfo} {c : CompositeId} {d : Composite} (hd : cs'[c]? = some d)
    (h : d.members.toList.all (fun mb => (layoutSize T cs' es' mb.type.ty).isSome && leafTy mb.type.ty) = true) :
    LaidOut T cs' es' (.composite c) := by
  have hm : ∀ mb ∈ d.members, (layoutSize T cs' es' mb.type.ty).isSome = true ∧ leafTy mb.type.ty = true := fun mb hmb => by
    have := List.all_eq_true.mp h mb (Array.mem_toList_iff.mpr hmb)
    simpa only [Bool.and_eq_true] using this
  refine .comp hd (fun mb hmb _ _ => (hm mb hmb).1) fun mb hmb _ => ?_
  have := (hm mb hmb).2
  exact .leaf (fun c hc => by rw [hc] at this; simp [leafTy] at this) (fun q n hc => by rw [hc] at this; simp [leafTy] at this)

/-- `struct fam { int n; int a[]; }` is laid out, its flexible array
member having no size: a whole `struct fam` value is copied without it
(C11 6.7.2.1p18). -/
theorem laidOut_fam : LaidOut T #[VerifiedCC.C.SemTestsStructs.famComp] #[] (.composite 0) := by
  refine .comp rfl (fun mb hmb _ hne => ?_) fun mb hmb _ => .leaf ?_ ?_
  · simp [VerifiedCC.C.SemTestsStructs.famComp] at hmb
    rcases hmb with rfl | rfl
    · rfl
    · exact absurd rfl (hne _)
  · simp [VerifiedCC.C.SemTestsStructs.famComp] at hmb
    rcases hmb with rfl | rfl <;> intro c h <;> cases h
  · simp [VerifiedCC.C.SemTestsStructs.famComp] at hmb
    rcases hmb with rfl | rfl <;> intro q n h <;> cases h

/-- `struct ft { double d; char c; char a[]; }`: 16 bytes, `a` at
offset 9. -/
def ftComp : Composite :=
  { tag := some "ft", isUnion := false,
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := VerifiedCC.C.SemTestsStructs.charTy, offset := 8, align := 1 },
      { name := some "a", type := .mk (.array VerifiedCC.C.SemTestsStructs.charTy .incomplete) {} none, offset := 9,
        align := 1 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := true, packed := false }

/-- Its bytes 9 to 15 are padding: only the flexible array member covers
them, and its bytes within the structure are padding (`PadAt.fam`; a
copy ignores it, C11 6.7.2.1p18), so an indeterminate one may be stored
as any byte (6.2.6.1p6). -/
theorem fam_tail_pad {o : Nat} (h₁ : 9 ≤ o) (h₂ : o < 16) : PadAt T #[ftComp] #[] (.composite 0) o := by
  refine .comp rfl h₂ (fun mb hmb hc => ?_) (fun mb hmb hc => ?_) <;>
  · simp [ftComp] at hmb
    rcases hmb with rfl | rfl | rfl
    · have := hc.2 8 rfl; dsimp only at this; omega
    · have := hc.2 1 rfl; dsimp only at this; omega
    · first | rfl | exact .fam

/-- `struct pp { int *p; int x; }`: 16 bytes, 12 to 15 padding. -/
def ppComp : Composite :=
  { tag := some "pp", isUnion := false,
    members := #[{ name := some "p", type := .mk (.pointer intTy) {} none, offset := 0, align := 8 },
      { name := some "x", type := intTy, offset := 8, align := 4 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def pp0 : Ptr := .blk 3 0 .whole

/-- A `struct pp` value whose `p` holds the eight fragments of a pointer
and whose `x` has an indeterminate first byte. -/
def ppBytes : List AByte :=
  (List.range 8).map (fun i => .frag pp0 i) ++ [.undef, .int 0, .int 0, .int 0] ++ List.replicate 4 .undef

theorem pp_nopad {o : Nat} (ho : o < 12) : ¬ PadAt T #[ppComp] #[] (.composite 0) o := by
  intro h
  cases h with
  | comp hd _ _ hp =>
    cases hd
    by_cases h8 : o < 8
    · have := hp { name := some "p", type := .mk (.pointer intTy) {} none, offset := 0, align := 8 }
        (by simp [ppComp]) ⟨Nat.zero_le _, fun s hs => by
          rw [show layoutSize T #[ppComp] #[] (QualType.mk (CType.pointer intTy) {} none).ty = some 8 from rfl] at hs; cases hs; dsimp only; omega⟩
      cases this
    · have := hp { name := some "x", type := intTy, offset := 8, align := 4 } (by simp [ppComp])
        ⟨by dsimp only; omega, fun s hs => by
          dsimp only at hs; rw [show layoutSize T #[ppComp] #[] intTy.ty = some 4 from rfl] at hs; cases hs; dsimp only; omega⟩
      cases this

/-- Storing it (an assignment's or initialisation's `PadStore`) keeps
its first 12 bytes, those of members, as they are: the pointer's
fragments and the indeterminate byte. Only padding takes unspecified
values (C17 6.2.6.1p6). So the copy's `p` is read back as the same
pointer, provenance included (`Mem.Decode.ptrWhole`). -/
theorem pad_store_ptr_kept {ws : List AByte} (m : Mem) (h : PadStore T #[ppComp] #[] (.composite 0) ppBytes ws) :
    ws.take 12 = ppBytes.take 12 ∧ Mem.Decode m .ptr (ws.take 8) m (.ptr pp0) := by
  obtain ⟨-, hlen, hall⟩ := h
  have hlen' : ppBytes.length = 16 := rfl
  have hk : ws.take 12 = ppBytes.take 12 := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take]
    split
    · rename_i hi
      have h1 : i < ppBytes.length := by omega
      have h2 : i < ws.length := by omega
      rcases hall i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2) with ⟨e, -⟩ | ⟨hp, -⟩
      · rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, e]
      · exact absurd hp (pp_nopad hi)
    · rfl
  refine ⟨hk, ?_⟩
  have : ws.take 8 = (ppBytes.take 12).take 8 := by rw [← hk, List.take_take]; rfl
  rw [this]
  exact .ptrWhole rfl

/-- `struct fv { int n; volatile int tail[]; }`: a whole copy ignores
the flexible array member (C11 6.7.2.1p18), so its volatile elements
give the structure no volatile part (`VolIn`): it is copied whole. -/
def fvComp : Composite :=
  { tag := some "fv", isUnion := false,
    members := #[{ name := some "n", type := intTy, offset := 0, align := 4 },
      { name := some "tail", type := .mk (.array vintTy .incomplete) {} none, offset := 4, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := true, packed := false }

/-- `struct uv { char c; volatile unsigned : 0; char d; }` (the
frontend's layout, `SemTestsStructAbiFrontend.frontend_unnamed_vol_bitfield`):
its unnamed volatile bit-field has no value, so the structure has no
volatile part (`VolIn`) and is copied whole. -/
def uvComp : Composite :=
  { tag := some "uv", isUnion := false,
    members := #[{ name := some "c", type := charTy, offset := 0, align := 1 },
      { name := none, type := .mk (.int .uint) { volatile := true } none, offset := 4, align := 4,
        bitField := some { unitOffset := 4, unitSize := 0, bitPos := 0, width := 0, «signed» := false } },
      { name := some "d", type := charTy, offset := 4, align := 1 }],
    size := 5, align := 1, complete := true, hasFlexibleArray := false, packed := false }

theorem unnamed_vol_novol : ¬ VolIn #[uvComp] (.mk (.composite 0) {} none) := by
  intro h
  cases h with
  | here h => cases h
  | elem h => cases h
  | member h hm hv hn =>
    cases h
    rename_i i _
    rcases i with _ | _ | _ | i <;> simp [memberOf, uvComp] at hm <;> subst hm
    · exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv
    · simp at hn
    · exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv

theorem fam_vol_novol : ¬ VolIn #[fvComp] (.mk (.composite 0) {} none) := by
  intro h
  cases h with
  | here h => cases h
  | elem h => cases h
  | member h hm hv _ =>
    cases h
    rename_i i _ _
    rcases i with _ | _ | i <;> simp [memberOf, fvComp] at hm <;> subst hm
    · exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv
    · cases hv with
      | here h => cases h
      | elem h => cases h
      | member h => cases h

/-- `union up { struct pt p; unsigned short raw; }`: byte 1 is padding
in `p` but data in `raw`. -/
def upComp : Composite :=
  { tag := some "up", isUnion := true,
    members := #[{ name := some "p", type := ptTy, offset := 0, align := 8 },
      { name := some "raw", type := .mk (.int .ushort) {} none, offset := 0, align := 2 }],
    size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false }

/-- So byte 1 of the union is no padding (a member uses it as data, C11
6.2.6.1p6), and a store keeps it (`PadStore`); byte 2, padding in `p`
and outside `raw`, is padding of the union. -/
theorem union_pad_covered :
    ¬ PadAt T (cs2.push upComp) #[] (.composite 13) 1 ∧ PadAt T (cs2.push upComp) #[] (.composite 13) 2 ∧
      ∀ bs ws b b', PadStore T (cs2.push upComp) #[] (.composite 13) bs ws → bs[1]? = some b → ws[1]? = some b' → b' = b := by
  have hn : ¬ PadAt T (cs2.push upComp) #[] (.composite 13) 1 := by
    intro h
    cases h with
    | comp hd _ _ hp =>
      rw [show (cs2.push upComp)[13]? = some upComp from rfl] at hd; cases hd
      have := hp { name := some "raw", type := .mk (.int .ushort) {} none, offset := 0, align := 2 } (by simp [upComp])
        ⟨Nat.zero_le _, fun s hs => by cases hs; decide⟩
      cases this
  refine ⟨hn, .comp (d := upComp) rfl (by decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_),
    fun bs ws b b' h h1 h2 => ?_⟩
  · simp [upComp] at hmb
    rcases hmb with rfl | rfl
    · rfl
    · simp [memberCovers] at hc
      have := hc 2 rfl; omega
  · simp [upComp] at hmb
    rcases hmb with rfl | rfl
    · refine .comp (d := VerifiedCC.C.SemTestsStructs.ptComp) rfl (by decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_)
      all_goals
        simp [VerifiedCC.C.SemTestsStructs.ptComp] at hmb
        rcases hmb with rfl | rfl | rfl <;> simp [memberCovers] at hc <;>
          first | omega | (have := hc _ rfl; first | omega | exact absurd this (by decide))
    · simp [memberCovers] at hc
      have := hc 2 rfl; omega
  · rcases h.2.2 1 b b' h1 h2 with ⟨e, -⟩ | ⟨hp, -⟩
    · exact e
    · exact absurd hp hn

/-- Bytes with no indeterminate one are stored as they are. -/
theorem padStore_refl {cs' : Array Composite} {es' : Array EnumInfo} {t : CType} {bs : List AByte} (hl : LaidOut T cs' es' t)
    (h : ∀ b ∈ bs, ∃ v, b = .int v) : PadStore T cs' es' t bs bs :=
  ⟨hl, rfl, fun _ b b' h1 h2 => .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm,
    fun _ => h b (List.mem_of_getElem? h1)⟩⟩

/-- So are any bytes of a type without padding. -/
theorem padStore_noPad {cs' : Array Composite} {es' : Array EnumInfo} {t : CType} {bs : List AByte} (hl : LaidOut T cs' es' t)
    (hn : ∀ i, ¬ PadAt T cs' es' t i) : PadStore T cs' es' t bs bs :=
  ⟨hl, rfl, fun i b b' h1 h2 => .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm,
    fun h => absurd h (hn i)⟩⟩

/-- And only as they are. -/
theorem padStore_noPad_eq {cs' : Array Composite} {es' : Array EnumInfo} {t : CType} {bs bs' : List AByte}
    (hn : ∀ i, ¬ PadAt T cs' es' t i) (h : PadStore T cs' es' t bs bs') : bs' = bs := by
  obtain ⟨-, hl, h⟩ := h
  refine List.ext_getElem? fun i => ?_
  cases h1 : bs[i]? with
  | none => rw [List.getElem?_eq_none_iff] at h1 ⊢; omega
  | some b =>
    cases h2 : bs'[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h2; have := (List.getElem?_eq_some_iff.mp h1).1; omega
    | some b' =>
      rcases h i b b' h1 h2 with ⟨rfl, -⟩ | ⟨hp, -⟩
      · rfl
      · exact absurd hp (hn i)

theorem ones_def : ∀ b ∈ ones, ∃ v, b = .int v := by
  intro b hb; simp [ones] at hb; exact ⟨1, hb⟩

/-! ### Lvalue conversion -/

theorem pt_size : objSize T cs2 #[] ptTy.ty = some 16 := rfl

/-- `s` read whole: its 16 bytes, the indeterminate padding byte
included (C17 6.2.6.1p6: a structure value is never a trap
representation), with one read per byte in the footprint. -/
theorem load_agg_bytes :
    Red X (.op (.conv .lvalue (lv ptTy) false false []) ptTy [.loc (.blk 0 0 .whole) []]) mPt
      (.val (.agg ptBytes) ([] ++ aggBits 0 0 16 ++ aggTouches false 0 0 16)) mPt :=
  .loadAgg (c := 0) (n := 16) (al := 8) rfl pt_novol rfl rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (al8 16 _ 8 (Nat.dvd_refl 8))) rfl) (fun _ _ ⟨_, hx, _⟩ => by cases hx)

/-- A whole read of a `struct pt` from an object of 8 bytes is undefined:
the structure does not fit. -/
theorem load_agg_oob_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.conv .lvalue (lv ptTy) false false []) ptTy [.loc (.blk 0 0 .whole) []]) (mObj 8) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ _ hn _ hl =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 16 := rfl
    rw [e] at hn; cases hn
    cases hl with
    | mk hr _ =>
      cases hr with
      | blk hb _ _ hsz =>
        simp only [mObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        simp [objWith, blk0] at hsz

/-- At offset 1 of the 24-byte block, aligned to 8, a `struct pt` fits
but is misaligned in every placement. -/
theorem mObj_misaligned : ¬ Mem.Aligned (mObj 24) (.blk 0 1 .whole) 8 := fun h => by
  have hc := VerifiedCC.C.SemTests.placement_one (objWith 24 (.object true) (.int 7)) 8 (by decide) (by decide)
    (by decide) (fun x hx => by simp [objWith, blk0] at hx)
  have := h _ hc
  simp [Mem.locOf] at this

/-- So a whole read of it there is undefined, for alignment alone
(`Mem.Resolve`). -/
theorem load_agg_misaligned (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.conv .lvalue (lv ptTy) false false []) ptTy [.loc (.blk 0 1 .whole) []]) (mObj 24) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ _ hn ha hl =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 16 := rfl
    have e' : objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 8 := rfl
    rw [e] at hn; cases hn
    rw [e'] at ha; cases ha
    cases hl with
    | mk hr _ =>
      cases hr with
      | blk _ _ _ _ hal => exact mObj_misaligned hal

/-- And so is a whole assignment to it there. -/
theorem assign_agg_misaligned (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy [.loc (.blk 0 1 .whole) [], .val (.agg ones) []]) (mObj 24) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | assignNullptr _ ht => cases ht
  | assignAgg _ _ _ hn ha _ _ hs =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 16 := rfl
    have e' : objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 8 := rfl
    rw [e] at hn; cases hn
    rw [e'] at ha; cases ha
    cases hs with
    | mk hr _ =>
      cases hr with
      | blk _ _ _ _ hal => exact mObj_misaligned hal

/-- A whole read whose designator's evaluation has an unsettled store to
a member of the object (`s[s[0].x++]` for `struct pt s[2]`, the store
to `s[0].x`, offset 4, pending) has no step (`WriteClash`, C17 6.5p2,
as `Red.load`): undefined (`Step.exprAggUB`). -/
theorem load_agg_clash (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.conv .lvalue (lv ptTy) false false []) ptTy [.loc (.blk 0 0 .whole) [⟨true, 0, 4, 4, false, false, false, .plain⟩]])
      mPt2 r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ _ hn _ hl hc =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 16 := rfl
    rw [e] at hn; cases hn
    cases hl with
    | mk hr _ =>
      cases hr with
      | blk =>
        exact hc ⟨false, 0, 4, 1, false, false, true, .plain⟩ (List.mem_append_right _ (List.mem_map.2 ⟨4, by simp, rfl⟩))
          ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, .inr (.inr (.inl ⟨rfl, rfl, by decide, by decide⟩))⟩

/-- A whole access touches every byte: it conflicts (C17 6.5p2) with an
unsequenced store to a member, `x` at offset 4. -/
theorem load_agg_touches : Conflict (aggTouches false 0 0 16) [⟨true, 0, 4, 4, false, false, false, .plain⟩] :=
  ⟨⟨false, 0, 4, 1, false, false, true, .plain⟩, by decide, ⟨true, 0, 4, 4, false, false, false, .plain⟩, by simp,
    ⟨rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl, by decide, by decide⟩)⟩, .inr rfl⟩

/-- `load_agg_touches` for the bytes `Red.loadAgg` and `Red.assignAgg`
record (`aggTouchesAt`): through the declared `s` each byte access is
plain, and the copy meets the store to `x` as before. -/
theorem load_agg_touches_at :
    Conflict (aggTouchesAt Mem.empty (lv ptTy) false 0 0 16) [⟨true, 0, 4, 4, false, false, false, .plain⟩] := by
  unfold Conflict Touch.Same; decide

def wTy : QualType := .mk (.composite 12) {} none

/-- The block of a `struct w` (`s`): 4 bytes. -/
def mW : Mem := mObj 4 (ty := L.declTy 0 wTy)

/-- The block of a `struct w [6]` (`s`, `a`): 24 bytes. -/
def mW6 : Mem := mObj 24 (ty := L.declTy 0 (fxArr wTy 6))

/-- The layout of `struct w`'s bit-field `b`. -/
def wBf : BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 0, width := 1, «signed» := false }

/-- `g(s, s.b = 1)` with `s` a `struct w`: the whole read of `s`
(`Red.loadAgg`) reads `b`'s bit (`aggBits`), so it conflicts (C17 6.5p2)
with the unsequenced store to the bit-field (`bfFoot`, which has no byte
entries, so the byte reads alone would not). -/
theorem load_agg_bitfield_conflict {v : Val} {f : Footprint} {m' : Mem}
    (h : Red X (.op (.conv .lvalue (lv wTy) false false []) wTy [.loc (.blk 0 0 .whole) []]) mW (.val v f) m') :
    Conflict f (bfFoot wBf true 0 0) := by
  cases h with
  | load _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv wTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ _ hn _ hl =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv wTy).ty.ty = some 4 := rfl
    rw [e] at hn; cases hn
    cases hl with
    | mk hr _ =>
      cases hr with
      | blk =>
        refine ⟨⟨false, 0, bfTouchBase, 1, false, false, true, .plain⟩, ?_, bfTouch wBf true 0 0, ?_, ?_, .inr rfl⟩
        · simp only [List.nil_append, List.mem_append, aggBits]
          exact .inl (List.mem_map.2 ⟨0, by simp, rfl⟩)
        · simp [bfFoot]
        · exact ⟨rfl, rfl, rfl, .inl ⟨by simp [bfTouch, wBf], by simp [bfTouch, wBf]⟩⟩

/-- `s[s[0].b++]` for `struct w s[...]`, `s[0].b` zero, read whole: the
read of `s[0]` is a value computation unsequenced with the pending store
to its bit-field `b` in the designator (C17 6.5p2), undefined
(`Red.loadAgg`'s `WriteClash`: its read of `b`'s bit, `aggBits`). -/
theorem load_agg_bf_clash_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.conv .lvalue (lv wTy) false false []) wTy [.loc (.blk 0 0 .whole) [bfTouch wBf true 0 0]]) mW6 r m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | defer hs => simp [storeLhs] at hs
  | load _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv wTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | loadNullptr _ ht => cases ht
  | loadAgg _ _ _ hn _ hl hc =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv wTy).ty.ty = some 4 := rfl
    rw [e] at hn; cases hn
    cases hl with
    | mk hr _ =>
      cases hr with
      | blk =>
        exact hc ⟨false, 0, bfTouchBase, 1, false, false, true, .plain⟩ (List.mem_append_left _ (List.mem_map.2 ⟨0, by simp, rfl⟩))
          ⟨bfTouch wBf true 0 0, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl,
            .inl ⟨by simp [bfTouch, wBf], by simp [bfTouch, wBf]⟩⟩

/-! ### Assignment -/

/-- `t[0] = s`, for `struct pt t[2]` and the value 16 bytes of 1:
`t[0]`'s 16 bytes are the value's, the next byte (of `t[1]`)
unchanged. -/
theorem assign_agg_stores :
    ∃ m', Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy [.loc (.blk 0 0 .whole) [], .val (.agg ones) []])
      mPt2 (.val (.agg ones) ([] ++ [] ++ aggBitWrites 0 0 16 ++ aggTouches true 0 0 16)) m' ∧
      ∃ blk, m'.blocks 0 = some blk ∧ Mem.getBytes blk 0 16 = ones ∧ blk.contents 16 = .int 7 := by
  refine ⟨_, .assignAgg (c := 0) (n := 16) (al := 8) rfl pt_novol rfl rfl rfl ?_ (padStore_refl (laidOut_flat rfl rfl) ones_def)
    (.mk (.blk rfl rfl rfl (by decide) (al8 32 _ 8 (Nat.dvd_refl 8))) rfl (by writable_bytes) rfl) ?_ ?_, _, rfl, ?_, ?_⟩
  · intro i j f g _ hf hg
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp [Conflict]
  · intro t _ ⟨x, hx, _⟩; simp at hx
  · exact fun ⟨off', hdrop, _⟩ => by simp [aggTouches, Footprint.base, TouchKind.base] at hdrop
  · decide
  · rfl

/-- An assignment to a `const` (read-only) object has no step. -/
theorem assign_agg_readonly_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy [.loc (.blk 0 0 .whole) [], .val (.agg ones) []])
      (mPt (.object false)) r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | assignNullptr _ ht => cases ht
  | assignAgg _ _ _ _ _ _ _ hs =>
    cases hs with
    | mk hr hb hw =>
      cases hr
      simp only [mPt, mObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp [objWith, blk0, Block.WritableBytes, Block.WritableAt, Block.isWritable] at hw

/-- `*p = *q` where `*q` is read from offset 8 of the object (a
`struct pt [2]`) `*p` is at offset 0 of: the objects overlap, not exactly, so the assignment is
undefined (C17 6.5.16.1p3), whatever the store would do. -/
theorem assign_agg_overlap_ub (bs : List AByte) (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy [.loc (.blk 0 0 .whole) [], .val (.agg bs) (aggTouches false 0 8 16)])
      mPt2 r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | assignNullptr _ ht => cases ht
  | assignAgg _ _ _ hn _ _ _ hs _ hov =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 16 := rfl
    rw [e] at hn; cases hn
    cases hs with
    | mk hr _ _ _ =>
      cases hr
      exact hov ⟨8, rfl, by decide, by decide, by decide⟩

def haA : Member := { name := some "a", type := .mk (.array intTy (.fixed 1)) {} none, offset := 16, align := 4 }

/-- `struct ha { struct pt s; int a[1]; }`, with an array member. -/
def haComp : Composite :=
  { tag := some "ha", isUnion := false,
    members := #[{ name := some "s", type := ptTy, offset := 0, align := 8 }, haA],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def Xh : Ctx :=
  { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := cs2.push haComp }] },
    act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

def haTy : QualType := .mk (.composite 13) {} none

/-- The block of a `struct ha` of `Xh`'s table (`h`): 24 bytes. -/
def mHa : Mem := mObj 24 (ty := Xh.L.declTy 0 haTy)

/-- The operands of the examples: `h` (`struct ha`) and `0`. -/
def hLv : Ast.Expr := .mk (.var (.local "h")) haTy .lvalue default
def zeroE : Ast.Expr := .mk (.intConst 0) intTy .rvalue default

theorem ha_arr : ArrIn (cs2.push haComp) haTy.ty := .member (i := 1) (mb := haA) rfl .here

theorem pt_noArr : ¬ ArrIn (cs2.push haComp) ptTy.ty := by
  intro h
  cases h with
  | member hm ha =>
    rename_i i mb
    rcases i with _ | _ | _ | i <;> simp [memberOf, cs2, cs, VerifiedCC.C.SemTestsStructs.ptComp] at hm <;> subst hm <;>
      cases ha

def bs24 : List AByte := List.replicate 24 (.int 1)

/-- `(struct ha)h`, GNU's cast of a structure to its own type: the value,
unchanged, marked as that of an object of temporary lifetime, since
`struct ha` has an array member (`Red.castAgg`, `TmpFp`, C11 6.2.4p8,
Codex round 24). So assigning it to 24 bytes at offset 8 of the block it
was read from is no inexact overlap (6.5.16.1p3): its value is read from
no object. -/
theorem cast_agg_tmp :
    Red Xh (.op (.conv .cast hLv false false []) haTy [.val (.agg bs24) (aggTouches false 0 0 24)]) mHa
        (.val (.agg bs24) (aggTouches false 0 0 24 ++ [tmpMark])) mHa ∧
      ¬ AggSrcOverlap (aggTouches false 0 0 24 ++ [tmpMark]) 0 8 24 := by
  refine ⟨.castAgg rfl rfl (.inl ⟨ha_arr, rfl⟩), ?_⟩
  rintro ⟨off', h, -⟩
  have := congrArg (fun l => (l[23]?).map Touch.size) h
  simp [aggTouches, tmpMark, Footprint.base, TouchKind.base] at this

/-- `(struct pt)s`: `struct pt` has no array part, so the value keeps
its footprint (`Red.castAgg`). -/
theorem cast_agg_identity (bs : List AByte) (fp : Footprint) :
    Red Xh (.op (.conv .cast (lv ptTy) false false []) ptTy [.val (.agg bs) fp]) mHa (.val (.agg bs) (fp ++ []))
      mHa :=
  .castAgg rfl rfl (.inr ⟨pt_noArr, rfl⟩)

/-- The missing value of a call (6.9.1p12) has no cast to a structure:
no step, so undefined. -/
theorem cast_agg_void_none :
    ¬ ∃ r' m', Red Xh (.op (.conv .cast hLv false false []) haTy [.val .void []]) mHa r' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc =>
    cases hc with
    | fltToInt _ h => cases h
    | fltToFlt _ h => cases h
    | fltToWide _ h => cases h
    | fltToCplx _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
    | toBoolEnum _ h => rcases h with h | h <;> cases h

/-- `u.a = flag ? seed : (0, u.c).s` with `flag` false (Codex round
19): `u.c`, a `struct ha` read whole at offset 0, has an array member,
so `(0, u.c)` is an object of temporary lifetime (C11 6.2.4p8) and its
value is marked (`Red.valR`, `TmpFp`, `tmpMark`); so is `(0, u.c).s`
(`Red.memberValAgg`); `?:` (of `struct pt`, no array) adds nothing. The
value of `s` is then read from no object, so `u.a` at offset 8,
overlapping `u.c.s` inexactly, is no overlap (`AggSrcOverlap`): the
assignment is defined. -/
theorem cond_tmp_branch (flag seed : Ast.Expr) :
    let fc := [] ++ aggTouches false 0 0 24 ++ [tmpMark]
    let fs := memberFp fc 24 0 16 ++ [tmpMark]
    Red Xh (.seqd (.comma zeroE hLv) haTy [] (.val (.agg bs24) (aggTouches false 0 0 24))) mHa
        (.val (.agg bs24) fc) mHa ∧
      Red Xh (.op (.member (.mk (.comma zeroE hLv) haTy .rvalue default) 13 0) ptTy [.val (.agg bs24) fc]) mHa
        (.val (.agg ((bs24.drop 0).take 16)) fs) mHa ∧
      Red Xh (.seqd (.cond flag seed (.mk (.member (.mk (.comma zeroE hLv) haTy .rvalue default) 13 0) ptTy .rvalue
          default)) ptTy [] (.val (.agg ((bs24.drop 0).take 16)) fs)) mHa
        (.val (.agg ((bs24.drop 0).take 16)) ([] ++ fs ++ [])) mHa ∧
      ¬ AggSrcOverlap ([] ++ fs ++ []) 0 8 16 := by
  refine ⟨.valR (.inr ⟨_, _, rfl⟩) (.inl ⟨ha_arr, rfl⟩),
    .memberValAgg (mb := { name := some "s", type := ptTy, offset := 0, align := 8 }) (n := 16) rfl rfl
      rfl rfl (by decide) (.inl ⟨ha_arr, rfl⟩),
    .valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨pt_noArr, rfl⟩), ?_⟩
  have e : memberFp ([] ++ aggTouches false 0 0 24 ++ [tmpMark]) 24 0 16 = [] ++ aggTouches false 0 0 24 ++ [tmpMark] := by
    decide
  rintro ⟨off', h, -⟩
  simp only [e] at h
  have := congrArg (fun l => (l[15]?).map Touch.size) h
  simp [aggTouches, tmpMark, Footprint.base] at this

/-- With `flag` true (Codex round 18), `u.b.s` is an lvalue, read from
`u` (`Red.loadAgg`, here at offset 8), and `?:` of `struct pt` adds
nothing (`TmpFp`): the assignment to `u.a` at offset 0 finds the read,
an inexact overlap, undefined (C17 6.5.16.1p3), whatever the other
operand is. -/
theorem cond_lvalue_branch (flag other : Ast.Expr) (bs : List AByte) :
    Red Xh (.seqd (.cond flag (rd ptTy) other) ptTy [] (.val (.agg bs) (aggTouches false 0 8 16))) mHa
        (.val (.agg bs) ([] ++ aggTouches false 0 8 16 ++ [])) mHa ∧
      AggSrcOverlap ([] ++ aggTouches false 0 8 16 ++ []) 0 0 16 :=
  ⟨.valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨pt_noArr, rfl⟩), ⟨8, rfl, by decide, by decide, by decide⟩⟩

/-- The block of a `struct pt` (`s`), aligned to 8, every byte 7. -/
def m7 : Mem := mem1 (blk0 (L.declTy 0 ptTy) 16 8 (.object true) .unit none false (.int 7))

def sevens : List AByte := Mem.getBytes (blk0 (L.declTy 0 ptTy) 16 8 (.object true) .unit none false (.int 7)) 0 16

/-- `s = s` through the rules: the read's footprint (`Red.loadAgg`, the
whole read of `s`) is the assignment's right operand's, an exact
overlap, so the store is made (`Red.assignAgg`) and the bytes are kept. -/
theorem assign_agg_self :
    Red X (.op (.conv .lvalue (lv ptTy) false false []) ptTy [.loc (.blk 0 0 .whole) []]) m7
        (.val (.agg sevens) ([] ++ aggBits 0 0 16 ++ aggTouches false 0 0 16)) m7 ∧
      ∃ m', Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy [.loc (.blk 0 0 .whole) [], .val (.agg sevens) ([] ++ aggBits 0 0 16 ++ aggTouches false 0 0 16)])
        m7 (.val (.agg sevens) ([] ++ ([] ++ aggBits 0 0 16 ++ aggTouches false 0 0 16) ++ aggBitWrites 0 0 16 ++
          aggTouches true 0 0 16)) m' ∧
        ∃ blk, m'.blocks 0 = some blk ∧ Mem.getBytes blk 0 16 = sevens := by
  have hal : Mem.Aligned m7 (.blk 0 0 .whole) 8 :=
    VerifiedCC.C.SemTestsR1.aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8)
  have h7 : ∀ b ∈ sevens, ∃ v, b = .int v := by intro b hb; simp [sevens, Mem.getBytes, blk0] at hb; exact ⟨7, hb.2.symm⟩
  refine ⟨.loadAgg (c := 0) (n := 16) (al := 8) rfl pt_novol rfl rfl rfl (.mk (.blk rfl rfl rfl (by decide) hal) rfl)
    (fun _ _ ⟨_, hx, _⟩ => by cases hx),
    _, .assignAgg (c := 0) (n := 16) (al := 8) rfl pt_novol rfl rfl rfl (VerifiedCC.C.SemTestsR1.noConflict_nil_left _)
      (padStore_refl (laidOut_flat rfl rfl) h7) (.mk (.blk rfl rfl rfl (by decide) hal) rfl (by writable_bytes) rfl) ?_
      (fun ⟨off', h, hne, _⟩ => by
        have := congrArg (·[0]?) h
        simp [aggTouches, Footprint.base, TouchKind.base] at this
        exact hne this.symm), _, rfl, by decide⟩
  intro t _ ⟨x, hx, hw, _⟩
  simp [aggTouchesAt, aggBitsAt, aggTouches, aggBits] at hx
  rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hw

/-- `s = s` (an exact overlap) is no overlap that 6.5.16.1p3 makes
undefined. -/
theorem assign_agg_exact_ok : ¬ AggSrcOverlap (aggTouches false 0 0 16) 0 0 16 := by
  rintro ⟨off', h, hne, -, -⟩
  have := congrArg (·[0]?) h
  simp [aggTouches, Footprint.base, TouchKind.base] at this
  exact hne this.symm

/-- The read the value comes from is found through `?:` and the comma
(`Red.valR` appends nothing after the chosen operand): `u.a = (x, u.b)`,
the comma's settled left operand first, is undefined when `u.b` overlaps
`u.a` inexactly. -/
theorem assign_agg_overlap_comma :
    AggSrcOverlap ([⟨false, 0, 20, 4, true, false, false, .plain⟩] ++ aggTouches false 0 8 16) 0 0 16 :=
  ⟨8, rfl, by decide, by decide, by decide⟩

/-- `s = e` where `e` has an unsettled store to `s.x` (bytes 4 to 7):
the assignment's store to every byte of `s` is unsequenced with it
(C17 6.5p2, 6.5.16p3), undefined (`WriteClash`). -/
theorem assign_agg_clash_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy [.loc (.blk 0 0 .whole) [], .val (.agg ones) [⟨true, 0, 4, 4, false, false, false, .plain⟩]])
      mPt r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | assignNullptr _ ht => cases ht
  | assignAgg _ _ _ hn _ _ _ hs hcl _ =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv ptTy).ty.ty = some 16 := rfl
    rw [e] at hn; cases hn
    cases hs with
    | mk hr _ _ _ =>
      cases hr
      exact hcl ⟨true, 0, 4, 1, false, false, true, .plain⟩ (by decide)
        ⟨⟨true, 0, 4, 4, false, false, false, .plain⟩, by simp, rfl, rfl, rfl, rfl, rfl, .inr (.inr (.inl ⟨rfl, rfl, by decide, by decide⟩))⟩

/-- `a[a[0].b++] = t` for `struct w a[...]`: the assignment's store to
`a[0]` is unsequenced with the pending store to its bit-field `b`
(C17 6.5p2), undefined (`WriteClash` with the store's bits, `aggBits`:
the bit-field store has no byte entries). -/
theorem assign_agg_bf_clash_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign (lv wTy) (rd wTy)) wTy [.loc (.blk 0 0 .whole) [bfTouch wBf true 0 0], .val (.agg (ones.take 4)) []])
      mW6 r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv wTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | assignNullptr _ ht => cases ht
  | assignAgg _ _ _ hn _ _ _ hs hcl _ =>
    have e : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (lv wTy).ty.ty = some 4 := rfl
    rw [e] at hn; cases hn
    cases hs with
    | mk hr _ _ _ =>
      cases hr
      exact hcl ⟨false, 0, bfTouchBase, 1, false, false, true, .plain⟩ (List.mem_append_left _ (List.mem_map.2 ⟨0, by simp, rfl⟩))
        ⟨bfTouch wBf true 0 0, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, .inl ⟨by simp [bfTouch, wBf], by simp [bfTouch, wBf]⟩⟩

/-- `struct w` has no volatile part. -/
theorem w_novol : ¬ VolIn cs2 wTy := by
  intro h
  cases h with
  | here h => exact absurd h (by decide)
  | elem h => cases h
  | member h hm hv _ =>
    rename_i c i mb _
    cases h
    rcases i with _ | i <;> simp [memberOf, cs2, cs, wComp] at hm <;> subst hm <;>
      exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv

/-- `s[1] = t` for `struct w s[...]` (one-bit `b`, 4 bytes), `s[1]` at
offset 4: `Red.assignAgg` emits the bit writes of `s[1]` (`aggBitWrites
0 4 4`), which meet the read of `s[1].b` (`Red.bfLoad`'s `bfFoot wBf
false 0 4`) and not that of `s[0].b`: `g(s[1] = t, s[1].b)` conflicts
(C17 6.5p2), `g(s[1] = t, s[0].b)` does not. -/
theorem assign_agg_offset_bits :
    (∃ m', Red X (.op (.assign (lv wTy) (rd wTy)) wTy [.loc (.blk 0 4 .whole) [], .val (.agg (ones.take 4)) []])
      mW6 (.val (.agg (ones.take 4)) ([] ++ [] ++ aggBitWrites 0 4 4 ++ aggTouches true 0 4 4)) m') ∧
      Conflict (aggBitWrites 0 4 4) (bfFoot wBf false 0 4) ∧
      ¬ Conflict (aggBitWrites 0 4 4) (bfFoot wBf false 0 0) := by
  refine ⟨⟨_, .assignAgg (c := 12) (n := 4) (al := 4) rfl w_novol rfl rfl rfl ?_
    (padStore_refl (laidOut_flat rfl rfl) (fun b hb => ones_def b (List.mem_of_mem_take hb)))
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 4 4 rfl (by decide) (Nat.dvd_refl 4))) rfl (by writable_bytes) rfl) ?_ ?_⟩, ?_, ?_⟩
  · intro i j f g _ hf hg
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp [Conflict]
  · intro t _ ⟨x, hx, _⟩; simp at hx
  · exact fun ⟨off', hdrop, _⟩ => by simp [aggTouches, Footprint.base, TouchKind.base] at hdrop
  · exact ⟨⟨true, 0, bfTouchBase + 32, 1, false, false, true, .plain⟩, List.mem_map.2 ⟨0, by simp, rfl⟩,
      bfTouch wBf false 0 4, List.mem_singleton_self _, ⟨rfl, rfl, rfl, .inl ⟨by simp [bfTouch, wBf], by simp [bfTouch, wBf]⟩⟩, .inl rfl⟩
  · rintro ⟨x, hx, y, hy, ⟨_, h⟩, _⟩
    simp only [aggBitWrites, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [bfFoot, List.mem_singleton] at hy; subst hy
    simp [bfTouch, wBf] at h; omega

/-- The operands of `=` conflict (an unsettled store in one, a read of
the same object in the other, both at offset 20 of `struct pt s[2]`,
outside `s[0]`): undefined (`NoConflict`), though the store itself clashes with
neither. -/
theorem assign_agg_conflict_ub (r : RExpr) (m' : Mem) :
    ¬ Red X (.op (.assign (lv ptTy) (rd ptTy)) ptTy
      [.loc (.blk 0 0 .whole) [⟨false, 0, 20, 4, false, false, false, .plain⟩], .val (.agg ones) [⟨true, 0, 20, 4, false, false, false, .plain⟩]]) mPt2 r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign _ hacc =>
    have e : accessOf X.L.target (X.L.enums X.act.unit) (lv ptTy).ty = none := rfl
    rw [e] at hacc; cases hacc
  | assignNullptr _ ht => cases ht
  | assignAgg _ _ _ _ _ hnc =>
    exact hnc 0 1 _ _ (by decide) rfl rfl
      ⟨⟨false, 0, 20, 4, false, false, false, .plain⟩, by simp, ⟨true, 0, 20, 4, false, false, false, .plain⟩, by simp, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inr rfl⟩

/-! ### Members of values that are not lvalues -/

/-- The bytes 0, 1, ..., 15. -/
def ramp : List AByte := (List.range 16).map fun i => .int (BitVec.ofNat 8 i)

def fcall : Ast.Expr := .mk (.var (.local "f")) ptTy .rvalue default

/-- `f().x`: the `int` at offset 4 of the value, 0x07060504 from its
bytes 4 to 7 (little-endian). -/
theorem member_val_reads :
    Red X (.op (.member fcall 0 1) intTy [.val (.agg ramp) []]) (mObj 24)
      (.val (.int 0x07060504) []) (mObj 24) := by
  have hb : (List.drop 4 ramp).take (Chunk.int 4 true).size = [.int 4, .int 5, .int 6, .int 7] := by decide
  have hv : (Val.int 0x07060504) = .int (intOfBytes true [4, 5, 6, 7]) := by decide
  refine .memberVal (mb := { name := some "x", type := intTy, offset := 4, align := 4 }) (ch := .int 4 true) (al := 4)
    rfl rfl rfl (by decide) ?_
  rw [hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
    (.other (fun _ _ h => nomatch h) .nil)))) rfl

/-- `f().x` is a node on structure values: with no step (the missing
value of a call, `.void`) it is undefined. -/
theorem agg_node_member {kids : List RExpr} : AggNodeIn T cs2 #[] (.member fcall 0 1) intTy kids :=
  ⟨rfl, _, rfl, .inl ⟨rfl, .inl rfl⟩⟩

def vsCall : Ast.Expr := .mk (.var (.local "f")) vsTy .rvalue default

/-- `f().v`, for `struct vs { volatile int v; }`, selects the volatile
member from the computed value (C17 6.5.2.3p3: a volatile-qualified
result, no lvalue): it reads no volatile object, so no event. -/
theorem member_val_volatile (m : Mem) :
    Red X (.op (.member vsCall 6 0) vintTy [.val (.agg [.int 1, .int 0, .int 0, .int 0]) []]) m (.val (.int 1) []) m := by
  have hv : (Val.int 1) = .int (intOfBytes true [1, 0, 0, 0]) := by decide
  refine .memberVal (mb := { name := some "v", type := vintTy, offset := 0, align := 4 }) (ch := .int 4 true) (al := 4)
    rfl rfl rfl (by decide) ?_
  have hb : (List.drop ({ name := some "v", type := vintTy, offset := 0, align := 4 } : Member).offset
      ([.int 1, .int 0, .int 0, .int 0] : List AByte)).take (Chunk.int 4 true).size = [.int 1, .int 0, .int 0, .int 0] :=
    by decide
  rw [hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
    (.other (fun _ _ h => nomatch h) .nil)))) rfl

/-- `struct vw { struct vs s; }`, `struct vs` (entry 6) having a volatile
part. -/
def vwComp : Composite :=
  { tag := some "vw", isUnion := false,
    members := #[{ name := some "s", type := vsTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def vwTy : QualType := .mk (.composite 13) {} none

def vwCall : Ast.Expr := .mk (.var (.local "f")) vwTy .rvalue default

def Xw : Ctx :=
  { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := cs2.push vwComp }] },
    act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

theorem vw_noArr : ¬ ArrIn (cs2.push vwComp) (.composite 13) := by
  intro h
  cases h with
  | member hmo ha =>
    rename_i i mb
    have e : (cs2.push vwComp)[13]? = some vwComp := rfl
    simp only [memberOf, e] at hmo
    rcases i with _ | i <;> simp [vwComp] at hmo
    subst hmo
    cases ha with
    | member hmo' ha' =>
      rename_i j mb'
      have e' : (cs2.push vwComp)[6]? = some vsComp := rfl
      simp only [memberOf, e'] at hmo'
      rcases j with _ | j <;> simp [vsComp] at hmo'
      subst hmo'
      cases ha'

/-- `f().s`, for `struct vw { struct vs s; }` with `struct vs { volatile
int v; }`: selecting `s` from the computed value accesses no volatile
object (C17 6.5.2.3p3), so it steps to `s`'s 4 bytes
(`Red.memberValAgg`), and `.v` of those steps too (`member_val_volatile`):
`f().s.v` has no event. -/
theorem member_val_agg_vol (m : Mem) :
    ∃ fp, Red Xw (.op (.member vwCall 13 0) vsTy [.val (.agg [.int 1, .int 0, .int 0, .int 0]) []]) m
      (.val (.agg [.int 1, .int 0, .int 0, .int 0]) fp) m :=
  ⟨_, .memberValAgg (mb := { name := some "s", type := vsTy, offset := 0, align := 4 }) (n := 4) (g := []) rfl rfl
    rfl rfl (by decide) (.inr ⟨vw_noArr, rfl⟩)⟩

/-- So `f().s` is a node on structure values, with a value as with the
missing value of a call (undefined, C17 6.9.1p12). -/
theorem agg_node_vol_member (bs : List AByte) :
    AggNodeIn T (cs2.push vwComp) #[] (.member vwCall 13 0) vsTy [.val (.agg bs) []] ∧
      AggNodeIn T (cs2.push vwComp) #[] (.member vwCall 13 0) vsTy [.val .void []] :=
  ⟨⟨rfl, _, rfl, .inl ⟨rfl, .inr ⟨⟨_, rfl⟩, rfl⟩⟩⟩, ⟨rfl, _, rfl, .inl ⟨rfl, .inr ⟨⟨_, rfl⟩, rfl⟩⟩⟩⟩

def eCall : Ast.Expr := .mk (.var (.local "f")) (.mk (.composite 11) {} none) .rvalue default

/-- `f().e`, for `struct e { enum E e; char c; }`: since E2a an
enumerated member of a complete entry wider than a byte has its
compatible type's access (`chunkOf`), so with a value the node is on
structure values (`Red.memberVal` reads it); with the missing value of a
call it is too, so undefined (C17 6.9.1p12) before the member's type
matters. -/
theorem agg_node_enum_member (bs : List AByte) :
    AggNodeIn T cs2 esE (.member eCall 11 0) (.mk (.enum 0) {} none) [.val (.agg bs) []] ∧
      AggNodeIn T cs2 esE (.member eCall 11 0) (.mk (.enum 0) {} none) [.val .void []] :=
  ⟨⟨rfl, _, rfl, .inl ⟨rfl, .inl rfl⟩⟩, ⟨rfl, _, rfl, .inr ⟨[], by simp⟩⟩⟩

def aTy : QualType := .mk (.composite 7) {} none
def bTy : QualType := .mk (.composite 8) {} none

/-- A structure of scalar members has no array part. -/
theorem noArr_flat {cs' : Array Composite} {c : CompositeId} {d : Composite} (hd : cs'[c]? = some d)
    (hm : ∀ mb ∈ d.members.toList, (∀ c', mb.type.ty ≠ .composite c') ∧ ∀ e n, mb.type.ty ≠ .array e n) :
    ¬ ArrIn cs' (.composite c) := by
  intro h
  cases h with
  | member hmo ha =>
    simp only [memberOf, hd] at hmo
    have hmem : _ ∈ d.members.toList := List.mem_of_getElem? (by simpa using hmo)
    obtain ⟨h1, h2⟩ := hm _ hmem
    have key : ∀ t, ArrIn cs' t → (∃ c', t = .composite c') ∨ ∃ e n, t = .array e n := fun t h => by
      cases h
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl ⟨_, rfl⟩
    rcases key _ ha with ⟨c', hc⟩ | ⟨e, n, he⟩
    · exact h1 _ hc
    · exact h2 _ _ he

theorem a_noArr {cs' : Array Composite} (hd : cs'[7]? = some aComp) : ¬ ArrIn cs' (.composite 7) :=
  noArr_flat hd (by
    intro mb hmb; simp [aComp] at hmb
    rcases hmb with rfl | rfl <;> exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩)

theorem b_noArr : ¬ ArrIn cs2 (.composite 8) := by
  intro h
  cases h with
  | member hmo ha =>
    rename_i i mb
    rcases i with _ | _ | i <;> simp [memberOf, cs2, cs, bComp] at hmo <;> subst hmo
    · exact a_noArr rfl ha
    · cases ha

/-- `(0, u.b).s` (the value of `u.b`, 12 bytes read at offset 0, then its
member `s`): the footprint ends with the read of `s`'s 8 bytes
(`memberFp`), so `u.a = (0, u.b).s` with `u.a` at offset 0 is an exact
overlap, defined (C17 6.5.16.1p3), not one at offset 4. -/
theorem member_val_agg_source :
    Red X (.op (.member (.mk (.var (.local "f")) bTy .rvalue default) 8 0) aTy
        [.val (.agg ((List.range 12).map fun _ => .int 0)) (aggTouches false 0 0 12)]) (mObj 24)
      (.val (.agg ((List.range 8).map fun _ => .int 0)) ((aggTouches false 0 0 12 ++ aggTouches false 0 0 8) ++ []))
        (mObj 24) ∧
      ¬ AggSrcOverlap ((aggTouches false 0 0 12 ++ aggTouches false 0 0 8) ++ []) 0 0 8 := by
  refine ⟨.memberValAgg (mb := { name := some "s", type := aTy, offset := 0, align := 4 }) (n := 8) rfl rfl
    rfl rfl (by decide) (.inr ⟨b_noArr, rfl⟩), ?_⟩
  rintro ⟨off', h, hne, -, -⟩
  have := congrArg (·[0]?) h
  simp [aggTouches, Footprint.base, TouchKind.base] at this
  exact hne this.symm

/-- `struct c3 { int x; struct a s; }`: `s` at offset 4. -/
def o3Comp : Composite :=
  { tag := some "c3", isUnion := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 },
      { name := some "s", type := aTy, offset := 4, align := 4 }],
    size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false }

theorem o3_noArr : ¬ ArrIn (cs2.push o3Comp) (.composite 13) := by
  intro h
  cases h with
  | member hmo ha =>
    rename_i i mb
    have e : (cs2.push o3Comp)[13]? = some o3Comp := rfl
    simp only [memberOf, e] at hmo
    rcases i with _ | _ | i <;> simp [o3Comp] at hmo <;> subst hmo
    · cases ha
    · exact a_noArr rfl ha

def Xm : Ctx :=
  { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := cs2.push o3Comp }] },
    act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

def bytes12 : List AByte := (List.range 12).map fun i => .int (BitVec.ofNat 8 i)

/-- `(0, v).s` for `struct c3 v` (12 distinct bytes read at offset 0):
the member's 8 bytes are those at offset 4, and the footprint ends with
their read at offset 4 of `v` (`memberFp`), so assigning it to the 8
bytes at offset 4 of `v` is an exact overlap, defined, and to those at
offset 0 an overlap, undefined (C17 6.5.16.1p3). -/
theorem member_val_agg_offset :
    Red Xm (.op (.member (.mk (.var (.local "f")) (.mk (.composite 13) {} none) .rvalue default) 13 1) aTy
        [.val (.agg bytes12) (aggTouches false 0 0 12)]) (mObj 24)
      (.val (.agg ((List.range 8).map fun i => .int (BitVec.ofNat 8 (i + 4))))
        ((aggTouches false 0 0 12 ++ aggTouches false 0 4 8) ++ [])) (mObj 24) ∧
      ¬ AggSrcOverlap ((aggTouches false 0 0 12 ++ aggTouches false 0 4 8) ++ []) 0 4 8 ∧
      AggSrcOverlap ((aggTouches false 0 0 12 ++ aggTouches false 0 4 8) ++ []) 0 0 8 := by
  refine ⟨?_, ?_, 4, by decide, by decide, by decide, by decide⟩
  · have := Red.memberValAgg (X := Xm) (e := .mk (.var (.local "f")) (.mk (.composite 13) {} none) .rvalue default)
      (c := 13) (i := 1) (ty := aTy) (bs := bytes12) (fp := aggTouches false 0 0 12) (m := mObj 24)
      (mb := { name := some "s", type := aTy, offset := 4, align := 4 }) (n := 8) (g := []) rfl rfl rfl rfl
      (by decide)
      (.inr ⟨o3_noArr, rfl⟩)
    exact this
  · rintro ⟨off', h, hne, -, -⟩
    have := congrArg (·[0]?) h
    simp [aggTouches, Footprint.base, TouchKind.base] at this
    exact hne this.symm

/-! ### The nodes on structure values -/

/-- The lvalue conversion of a `struct pt` is a node on structure values
(`Step.exprAggUB`: with no step, undefined). -/
theorem agg_node_load {kids : List RExpr} : AggNodeIn T cs2 #[] (.conv .lvalue (lv ptTy) false false []) ptTy kids :=
  ⟨rfl, pt_novol, ⟨0, rfl⟩, rfl⟩

/-- So the whole read of a `struct pt` from an 8-byte object, which has
no step (`load_agg_oob_ub`), is undefined: the state goes wrong. -/
theorem load_agg_oob_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.op (.conv .lvalue (lv ptTy) false false []) ptTy [.loc (.blk 0 0 .whole) []]) c k X.act stk (mObj 8))
      none .wrong :=
  .exprAggUB (r' := .val .void []) (Plug.here) (fun k hk => by simp at hk; subst hk; rfl) agg_node_load .refl
    (fun ⟨r, m', h⟩ => load_agg_oob_ub r m' h)

/-- A structure with a volatile member is not: its whole read would
access the volatile member, whose accesses are events. -/
theorem agg_node_volatile_member {kids : List RExpr} :
    ¬ AggNodeIn T cs2 #[] (.conv .lvalue (lv vsTy) false false []) vsTy kids := by
  rintro ⟨-, hv, -⟩
  exact hv (.member (i := 0) (mb := { name := some "v", type := vintTy, offset := 0, align := 4 }) rfl rfl (.here rfl) (.inl rfl))

/-! ### The boundary -/

/-- `struct bc { _Bool b; char c; }` has no padding. -/
theorem bc_noPad {es' : Array EnumInfo} : ∀ i, ¬ PadAt T cs2 es' (.composite 4) i := by
  intro i h
  cases h with
  | comp hd hlt _ hp =>
    rw [show cs2[4]? = some bcComp from rfl] at hd; cases hd
    rcases i with _ | _ | i
    · have := hp { name := some "b", type := boolTy, offset := 0, align := 1 } (by simp [bcComp])
        ⟨Nat.le_refl _, fun s hs => by
          rw [show layoutSize T cs2 es' boolTy.ty = some 1 from rfl] at hs; cases hs; decide⟩
      cases this
    · have := hp { name := some "c", type := charTy, offset := 1, align := 1 } (by simp [bcComp])
        ⟨Nat.le_refl _, fun s hs => by
          rw [show layoutSize T cs2 es' charTy.ty = some 1 from rfl] at hs; cases hs; decide⟩
      cases this
    · have : bcComp.size = 2 := rfl; omega

theorem laidOut_bc {es' : Array EnumInfo} : LaidOut T cs2 es' (.composite 4) := laidOut_flat rfl rfl

/-- An indeterminate byte of a structure passed to the environment is any
byte. -/
theorem toAbi_agg_indet_any (v : BitVec 8) :
    ToAbi T cs2 #[] Mem.empty (.composite 4) (.agg [.int 7, .undef]) Mem.empty (.agg [7, v]) :=
  .agg rfl (padStore_noPad laidOut_bc bc_noPad) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) .nil))
    (.cons (.inl rfl) (.cons (.inr rfl) .nil))

/-- An outgoing structure has as many bytes as its size: one byte is no
`struct bc`. -/
theorem toAbi_agg_size (m' : Mem) :
    ¬ ToAbi T cs2 #[] Mem.empty (.composite 4) (.agg [.int 7]) m' (.agg [7]) := by
  intro h
  cases h with
  | agg hn => exact absurd hn (by decide)

/-- A defined byte is itself. -/
theorem toAbi_agg_defined (v w : BitVec 8) (m' : Mem)
    (h : ToAbi T cs2 #[] Mem.empty (.composite 4) (.agg [.int 7, .int 1]) m' (.agg [v, w])) : v = 7 := by
  cases h with
  | agg _ hp _ hb =>
    obtain rfl := padStore_noPad_eq bc_noPad hp
    cases hb with
    | cons h _ => simp [Mem.intByte] at h; exact h.symm

/-- A `struct pt` from the environment has 16 bytes: 15 is no such
value, 16 is. -/
theorem ofAbi_agg_size (m' : Mem) (v : Val) :
    ¬ OfAbi T cs2 #[] Mem.empty (.composite 0) (.agg (List.replicate 15 0)) m' v ∧
      OfAbi T cs2 #[] Mem.empty (.composite 0) (.agg (List.replicate 16 0)) Mem.empty
        (.agg ((List.replicate 16 (0 : BitVec 8)).map .int)) := by
  refine ⟨fun h => ?_, .agg rfl⟩
  cases h with
  | agg hn => exact absurd hn (by decide)

/-- A `_Bool` member's byte from the environment is not checked: the
structure holding the non-value representation 2 is no trap
representation (C17 6.2.6.1p6); reading the member as a `_Bool` is what
is undefined (`Mem.Decode`). -/
theorem ofAbi_agg_bool_any :
    OfAbi T cs2 #[] Mem.empty (.composite 4) (.agg [2, 0]) Mem.empty (.agg [.int 2, .int 0]) :=
  .agg rfl

def pteeMem : Mem := mem1 (blk0 fxLong 8 8 (.object true) .unit (some 0x1238) false)

/-- Such a structure does cross the boundary (`ToAbi.agg`): its pointer
fragment's block is exposed (`Mem.ExposeFrags.fragLive`), and the bytes
are read with the address revealed (`AbiBytes`); `toAbi_agg_ptr_exposes`
then says what any such crossing does. -/
theorem toAbi_agg_ptr_ok :
    ∃ m' vs, ToAbi T cs2 #[] pteeMem (.composite 4) (.agg [.frag (.blk 0 0 .whole) 0, .int 1]) m' (.agg vs) := by
  have hb : pteeMem.blocks 0 = some (blk0 fxLong 8 8 (.object true) .unit (some 0x1238) false) := rfl
  have he : Mem.ExposeFrags pteeMem [.frag (.blk 0 0 .whole) 0, .int 1]
      (pteeMem.update 0 { blk0 fxLong 8 8 (.object true) .unit (some 0x1238) false with exposed := true }) :=
    .fragLive (v := BitVec.ofNat 64 (0x1238 + 0)) (show pteeMem.isAlive 0 from by simp [Mem.isAlive, hb, blk0])
      (.blk hb (by decide) (.mk (.known hb rfl rfl) hb)) (.other (fun _ _ h => nomatch h) .nil)
  have hab : ∀ m (bs : List AByte), ∃ vs, AbiBytes m bs vs := by
    intro m bs
    induction bs with
    | nil => exact ⟨[], .nil⟩
    | cons b bs ih =>
      obtain ⟨vs, h⟩ := ih
      cases hi : m.intByte b with
      | none => exact ⟨0 :: vs, .cons (.inr hi) h⟩
      | some v => exact ⟨v :: vs, .cons (.inl hi) h⟩
  obtain ⟨vs, hvs⟩ := hab (pteeMem.update 0 { blk0 fxLong 8 8 (.object true) .unit (some 0x1238) false with exposed := true })
    [.frag (.blk 0 0 .whole) 0, .int 1]
  have hlen : vs.length = 2 := by
    have : ∀ m bs vs, AbiBytes m bs vs → vs.length = bs.length := by
      intro m bs vs h; induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact this _ _ _ hvs
  refine ⟨_, vs, .agg (by rw [hlen]; rfl)
    ⟨laidOut_flat rfl rfl, rfl, fun i b b' h1 h2 => .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm,
      fun hp => absurd hp (bc_noPad i)⟩⟩ he hvs⟩

/-- A pointer passed to the environment only as a structure's bytes
exposes its block, as a pointer argument does (so that the call's
`ExposeClosure` shares it), and the environment sees its address. -/
theorem toAbi_agg_ptr_exposes (m' : Mem) (v w : BitVec 8)
    (h : ToAbi T cs2 #[] pteeMem (.composite 4) (.agg [.frag (.blk 0 0 .whole) 0, .int 1]) m' (.agg [v, w])) :
    (∃ blk, m'.blocks 0 = some blk ∧ blk.exposed = true) ∧ v = 0x38 := by
  cases h with
  | agg _ hp he hb =>
    obtain rfl := padStore_noPad_eq bc_noPad hp
    cases he with
    | fragLive _ hp he' =>
      cases he'; rename_i he''; cases he''
      have e : pteeMem.norm (.blk 0 0 .whole) = .blk 0 0 .whole := rfl
      rw [e] at hp
      cases hp with
      | blk _ _ hx =>
        cases hx with
        | mk hr hb1 =>
          cases hr with
          | known hb0 _ ha =>
            simp only [pteeMem, mem1, ↓reduceIte, Option.some.injEq] at hb0 hb1; subst hb0; subst hb1
            simp only [blk0, Option.some.injEq] at ha; subst ha
            refine ⟨⟨_, rfl, rfl⟩, ?_⟩
            cases hb with
            | cons h _ =>
              rcases h with h | h <;> rw [show Mem.intByte _ (.frag (.blk 0 0 .whole) 0) = some 0x38 from rfl] at h
              · exact (Option.some.inj h).symm
              · cases h
          | fresh hb0 _ hn =>
            simp only [pteeMem, mem1, ↓reduceIte, Option.some.injEq] at hb0; subst hb0; simp [blk0] at hn
    | fragDead hl _ =>
      rw [show pteeMem.norm (.blk 0 0 .whole) = .blk 0 0 .whole from rfl] at hl
      exact (hl (by simp [Mem.LivePtr, Mem.isAlive, pteeMem, mem1, blk0])).elim
    | other hne _ => exact absurd rfl (hne _ _)

/-- Two units whose composite 0 differs: `struct pt` (16 bytes) in unit 0,
`union u` (4 bytes) in unit 1. -/
def uTy : QualType := .mk (.composite 0) {} none
def uVar : LocalVar := { name := "s", type := uTy, align := 4, loc := default }
def uParam : Param := { var := uVar, incoming := uTy }
def gBody : FunctionBody := { params := #[uParam], locals := #[], body := .ret none }

/-- `int g(union u s) { ... }`, of unit 1, whose composite 0 is
`union u { int i; char c; }` (4 bytes); unit 0's is `struct pt` (16). -/
def gF : FunctionDecl := { VerifiedCC.C.SemTests.fd "g" .external .external (some gBody) with type := .mk intTy [uTy] false true }

def L2u : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P, { P with composites := #[VerifiedCC.C.SemTestsStructs.uComp], functions := #[gF] }] }

/-- `g`, exported, shared at 64. -/
def gMem : Mem := mem1 (blk0 .untyped 1 1 (.function (some 1) "g") .unit (some 64) true)

theorem callIn_agg_target : CallInTarget L2u gMem 64 1 gF gBody :=
  ⟨0, _, "g", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩

/-- **A callback into a function with a structure or union parameter is
outside the ABI relation's domain** (`DefCovered`: the passed type is no
scalar of the slice): its event is `callInUncovered`, the environment's
violation, with operations it keeps, and a `callIn` there is impossible,
of any arguments (`CallInShape`), not even the environment's violation.
The target is asked for in each memory it is judged in (`CallInMem`,
issue #487). -/
theorem callIn_agg_uncovered (E : EnvSpec) (log : List Event) (stk : List Frame) {m m₁ : Mem} {f : Nat}
    {ops} {d : FunctionDecl} {body : FunctionBody} (hops : m.EnvOps (E.area log) ops m₁)
    (ht : ∀ m', CallInMem (E.area log) m ops m' → CallInTarget L2u m' f 1 d body)
    (huniq : ∀ m', CallInMem (E.area log) m ops m' →
      ∀ u' d' body', CallInTarget L2u m' f u' d' body' → u' = 1 ∧ d' = d ∧ body' = body)
    (hp : body.params.toList.map (·.incoming.ty) = [.composite 0]) (args : List AbiVal) (lo top : Nat) :
    EnvViolation L2u E log stk m (.callInUncovered f ops) ∧ ¬ EnvViolation L2u E log stk m (.callIn f args ops lo top) := by
  have hnc : DefCovered L2u.target (L2u.comps 1) (L2u.enums 1) d.type body = false := by
    obtain ⟨q, hq, hq'⟩ : ∃ q ∈ body.params.toList, q.incoming.ty = .composite 0 := by
      have : CType.composite 0 ∈ body.params.toList.map (·.incoming.ty) := by rw [hp]; exact List.mem_singleton_self _
      simpa using this
    simp only [DefCovered, Bool.and_eq_false_iff, List.all_eq_false]
    exact .inr ⟨q, hq, by simp [hq', abiScalar, CType.nonAtomic]⟩
  refine ⟨.inr ⟨m₁, hops, 1, d, body, ht m₁ (.inr hops), hnc⟩, ?_⟩
  have key : ∀ m', CallInMem (E.area log) m ops m' → ¬ CallInShape L2u m' f args := by
    rintro m' hm' (hn | ⟨u', d', body', h, hc, -⟩)
    · exact hn ⟨_, _, _, ht m' hm'⟩
    · obtain ⟨rfl, rfl, rfl⟩ := huniq m' hm' u' d' body' h
      rw [hnc] at hc; cases hc
  rintro (⟨h, -⟩ | ⟨m', h', h, -⟩)
  · exact key m (.inl rfl) h
  · exact key m' (.inr h') h

/-- An external call made from unit 1 with a result of its composite 0,
`union u` (4 bytes), reads the result with unit 1's table: 16 bytes do
not have its shape (`RetShape`), so that return is impossible, no
violation; 4 bytes are a value, so their return, with operations and a
contract the environment keeps, is no violation either. -/
theorem extRet_agg_unit_table (E : EnvSpec) (log : List Event) {m m₁ : Mem} {ops}
    (hops : m.EnvOps (E.area log) ops m₁) (hnb : ¬ m.EnvBadOps (E.area log) ops) (f : String) (args : List AbiVal)
    (hist : List Event) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (ha : a.unit = 1) (stk : List Frame)
    (hal : (E.contract f).allowed .c17 (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet (some (.agg (List.replicate 4 0))) ops))
    (hbr : ∀ m₂, m.EnvOps (E.area log) ops m₂ → ¬ RetBreach log m₂) :
    ¬ EnvViolation L2u E log (.pending f args hist (.mk (.composite 0) {} none) e c k a :: stk) m
        (.extRet (some (.agg (List.replicate 16 0))) ops) ∧
      ¬ EnvViolation L2u E log (.pending f args hist (.mk (.composite 0) {} none) e c k a :: stk) m
        (.extRet (some (.agg (List.replicate 4 0))) ops) ∧
      OfAbiRet L2u (L2u.comps a.unit) (L2u.enums a.unit) m₁ (.composite 0) (some (.agg (List.replicate 4 0))) m₁
        (.agg ((List.replicate 4 0).map .int)) := by
  have hv : OfAbiRet L2u (L2u.comps a.unit) (L2u.enums a.unit) m₁ (.composite 0) (some (.agg (List.replicate 4 0))) m₁
      (.agg ((List.replicate 4 0).map .int)) := by rw [ha]; exact .val (.agg rfl)
  refine ⟨fun h => ?_, ?_, hv⟩
  · have h₁ : (if retInMem L2u.target (L2u.comps a.unit) (L2u.enums a.unit) (.composite 0) then some (.int 64)
        else tyShape L2u.target (L2u.comps a.unit) (L2u.enums a.unit) (.composite 0)) = some (.agg 16) := h.1
    rw [ha] at h₁
    exact absurd h₁ (by decide)
  · rintro ⟨-, hbad | ⟨m₂, hops₂, hnp | hnc | ⟨_, _, _, _, _, _, _, _, _, hst, hnr⟩ | hr⟩⟩
    · exact hnb hbad
    · exact hnp _ _ _ _ _ _ _ _ _ rfl
    · exact hnc hal
    · cases hst
      exact hnr ⟨_, _, by unfold ExtRetVal; rw [ha, if_neg (by decide)]; exact .val (.agg rfl)⟩
    · exact hbr _ hops₂ hr

/-- The successful step reads with the unit's table too: an external
result of 4 bytes resumes the caller in unit 1 (`Step.extRet`). -/
theorem extRet_agg_step (E : EnvSpec) (log : List Event) {m m₁ : Mem} {ops} {f : String} {args : List AbiVal}
    {hist : List Event} {e e' : RExpr} {fp : Footprint} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    (hal : (E.contract f).allowed .c17 (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.lastView m.sharedView (.extRet (some (.agg (List.replicate 4 0))) ops))
    (hops : m.EnvOps (E.area log) ops m₁) (ha : a.unit = 1)
    (hp : PlugRet e (.hole fp) (.val (.agg ((List.replicate 4 0).map .int)) fp.settleCall) e')
    (hbr : ¬ RetBreach log m₁) :
    Step L2u E log (.wait (.pending f args hist (.mk (.composite 0) {} none) e c k a :: stk) m)
      (some (.extRet (some (.agg (List.replicate 4 0))) ops)) (.expr e' c k { a with outDest := none } stk (m₁.endEnvWrite a.outDest).popView) :=
  .extRet hal hops (by unfold ExtRetVal; rw [ha, if_neg (by decide)]; exact .val (.agg rfl)) hp hbr

/-- The callback is reachable: `g` is shared at 64, and its parameter `s`
could be bound to 4 bytes (a new block 1 holding them). But `g` takes a
`union u`, so its call in is `callInUncovered`, and no `callIn` at 64
steps (`Step.callIn` needs `DefCovered`), not even with those 4 bytes. -/
theorem callIn_agg_reachable (E : EnvSpec) (log : List Event) (stk : List Frame) :
    EnvViolation L2u E log stk gMem (.callInUncovered 64 []) ∧
      ∃ a' m₃ bs, BindParams L2u (Act.start 1 gF gBody) gMem gBody.params.toList
          [.agg ((List.replicate 4 0).map .int)] a' m₃ bs ∧
        (m₃.blocks 1).map (fun blk => (List.range 4).map blk.contents) = some ((List.replicate 4 0).map .int) ∧
        ∀ s, ¬ Step L2u E log (.wait stk gMem) (some (.callIn 64 [.agg (List.replicate 4 0)] [] 0 0)) s := by
  have hcons : (gMem.alloc 4 4 (L2u.declTy 1 uTy) (.object true) .unit false).1.Consistent (fun b => if b = 0 then 64 else 4096) := by
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
      simp [Mem.alloc, Mem.update, gMem, mem1] at hc⟩
    · by_cases h0 : b = 0
      · subst h0; simp [Mem.alloc, Mem.update, gMem, mem1, blk0] at hb; subst hb
        exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
      · by_cases h1 : b = 1
        · subst h1; simp [Mem.alloc, Mem.update, gMem, mem1] at hb; subst hb
          exact ⟨by decide, by decide, by decide, fun _ h => by cases h⟩
        · simp [Mem.alloc, Mem.update, gMem, mem1, h0, h1] at hb
    · have hb01 : ∀ x, (gMem.alloc 4 4 (L2u.declTy 1 uTy) (.object true) .unit false).1.blocks x ≠ none → x = 0 ∨ x = 1 := by
        intro x hx; by_cases h0 : x = 0
        · exact .inl h0
        · by_cases h1 : x = 1
          · exact .inr h1
          · simp [Mem.alloc, Mem.update, gMem, mem1, h0, h1] at hx
      rcases hb01 b (by rw [hb]; simp) with rfl | rfl <;> rcases hb01 b' (by rw [hb']; simp) with rfl | rfl
      · exact absurd rfl hne
      · simp [Mem.alloc, Mem.update, gMem, mem1, blk0] at hb hb'; subst hb; subst hb'; simp
      · simp [Mem.alloc, Mem.update, gMem, mem1, blk0] at hb hb'; subst hb; subst hb'; simp
      · exact absurd rfl hne
  have hb : BindParams L2u (Act.start 1 gF gBody) gMem gBody.params.toList [.agg ((List.replicate 4 0).map .int)] _ _
      [1] :=
    .consAgg (c := 0) (n := 4) rfl (novol_flat rfl rfl rfl rfl) rfl (by decide) ⟨_, hcons⟩
      (padStore_refl (laidOut_flat rfl rfl) (by simp))
      (.mk (.blk rfl rfl rfl (by decide) fun pl hc => by
        have := (hc.1.1 1 _ rfl).1; simpa [Mem.locOf, Mem.alloc, gMem, mem1] using this) rfl rfl) .nil
  have huniq : ∀ u d body, CallInTarget L2u gMem 64 u d body → u = 1 ∧ d = gF ∧ body = gBody := by
    rintro u d body ⟨b, blk, f, hb, -, -, -, hk, hd, -⟩
    by_cases h0 : b = 0
    · subst h0
      simp only [gMem, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      cases hk
      have : L2u.funDefIn 1 "g" = some (gF, gBody) := rfl
      rw [this] at hd; cases hd
      exact ⟨rfl, rfl, rfl⟩
    · simp [gMem, mem1, h0] at hb
  have hnc : DefCovered L2u.target (L2u.comps 1) (L2u.enums 1) gF.type gBody = false := by decide
  have hm : ∀ {P : Mem → Prop}, P gMem → ∀ m', CallInMem (E.area log) gMem [] m' → P m' := by
    rintro P hP m' (rfl | h)
    · exact hP
    · cases h; exact hP
  have hagg := callIn_agg_uncovered E log stk (args := []) .nil (hm callIn_agg_target) (hm huniq) rfl 0 0
  refine ⟨hagg.1, _, _, _, hb, ?_, fun s h => ?_⟩
  · simp [Mem.alloc, Mem.update, Mem.commit, gMem, mem1, Mem.setBytes, List.range_succ]
  · have hn : ∀ u d body, CallInTarget L2u gMem 64 u d body →
        DefCovered L2u.target (L2u.comps u) (L2u.enums u) d.type body = false := by
      intro u d body h
      obtain ⟨rfl, rfl, rfl⟩ := huniq u d body h
      exact hnc
    cases h with
    | callIn _ h hc hops => cases hops; rw [hn _ _ _ h] at hc; cases hc
    | callInVol _ h hc hops => cases hops; rw [hn _ _ _ h] at hc; cases hc
    | callInUB _ h hc hops => cases hops; rw [hn _ _ _ h] at hc; cases hc
    | envBad h => exact (callIn_agg_uncovered E log stk .nil (hm callIn_agg_target) (hm huniq) rfl _ _ _).2 h
    | asmBad h => cases h
    | envPlaceUB _ _ hr => obtain ⟨_, _, _, h, hc, -⟩ := hr; rw [hn _ _ _ h] at hc; cases hc


/-- A structure function reaching its `}` returns, to the environment,
any 16 bytes for a `struct pt`, and not 15. -/
theorem toAbiRet_missing_agg (bs : List (BitVec 8)) (h : bs.length = 16) (m' : Mem) :
    ToAbiRet L cs2 #[] Mem.empty (.composite 0) .void Mem.empty (some (.agg bs)) ∧
      ¬ ToAbiRet L cs2 #[] Mem.empty (.composite 0) .void m' (some (.agg (List.replicate 15 0))) := by
  refine ⟨.missingAgg (by rw [h]; rfl), fun h' => ?_⟩
  cases h' with
  | val h' => cases h'
  | missingAgg hn => exact absurd hn (by decide)

/-! ### Padding -/

/-- Byte 1 of a `struct pt` (after `c`) is padding; byte 4 (`x`'s first)
is not. -/
theorem pad_at_padding {es' : Array EnumInfo} : PadAt T cs2 es' (.composite 0) 1 ∧ ¬ PadAt T cs2 es' (.composite 0) 4 := by
  refine ⟨.comp rfl (by decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_), fun h => ?_⟩
  · simp [cs2, cs, ptComp] at hmb
    rcases hmb with rfl | rfl | rfl <;> simp [memberCovers] at hc <;> (try have := hc _ rfl) <;> first | omega | exact absurd this (by decide)
  · simp [cs2, cs, ptComp] at hmb
    rcases hmb with rfl | rfl | rfl <;> simp [memberCovers] at hc <;> (try have := hc _ rfl) <;> first | omega | exact absurd this (by decide)
  · cases h with
    | comp hd _ _ hp =>
      simp [cs2, cs] at hd; subst hd
      have := hp { name := some "x", type := intTy, offset := 4, align := 4 } (by simp [ptComp])
        ⟨by decide, fun s hs => by cases hs; decide⟩
      cases this

/-- Tail padding after a two-dimensional array member is padding too
(`layoutSize`). -/
theorem pad_at_md : PadAt T cs2 #[] (.composite 9) 5 := by
  refine .comp rfl (by show 5 < 8; decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_)
  all_goals
    simp [cs2, cs, mdComp] at hmb
    rcases hmb with rfl | rfl <;> simp [memberCovers] at hc <;>
      first | omega | (have := hc _ rfl; first | omega | exact absurd this (by decide))

/-- So is tail padding after a `long double` member, which occupies its
16 bytes though no rule reads it (`layoutSize`). -/
theorem pad_at_ldouble : PadAt T cs2 #[] (.composite 10) 17 := by
  refine .comp rfl (by show 17 < 32; decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_)
  all_goals
    simp [cs2, cs, ldComp] at hmb
    rcases hmb with rfl | rfl <;> simp [memberCovers] at hc <;>
      first | omega | (have := hc _ rfl; first | omega | exact absurd this (by decide))

/-- Within a `long double` member, the six bytes after its ten value
bytes (x87 extended) are padding too (`PadAt.flt`). -/
theorem pad_at_ldouble_tail : PadAt T cs2 #[] (.composite 10) 12 ∧ ¬ PadAt T cs2 #[] (.float .longDouble) 9 := by
  refine ⟨.comp rfl (by show 12 < 32; decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_), fun h => ?_⟩
  · simp [cs2, cs, ldComp] at hmb
    rcases hmb with rfl | rfl <;> simp [memberCovers] at hc ⊢ <;>
      first | omega | (have := hc _ rfl; first | omega | exact absurd this (by decide))
  · simp [cs2, cs, ldComp] at hmb
    rcases hmb with rfl | rfl
    · exact .flt (by decide) (by decide)
    · simp [memberCovers] at hc
  · cases h with
    | flt h _ => exact absurd h (by decide)

/-- A bit-field covers the bytes holding its bits, not its whole storage
unit: in `struct w { unsigned b : 1; }`, byte 1 is padding, byte 0 is not. -/
theorem pad_at_bitfield : PadAt T cs2 #[] (.composite 12) 1 ∧ ¬ PadAt T cs2 #[] (.composite 12) 0 := by
  refine ⟨.comp rfl (by show 1 < 4; decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_), fun h => ?_⟩
  · simp [cs2, cs, wComp] at hmb; subst hmb; simp [memberCovers, wMb, bf1] at hc
  · simp [cs2, cs, wComp] at hmb; subst hmb; simp [memberCovers, wMb, bf1] at hc
  · cases h with
    | comp hd _ hbf _ =>
      rw [show cs2[12]? = some wComp from rfl] at hd; cases hd
      have := hbf wMb (by simp [wComp]) (by simp [memberCovers, wMb, bf1])
      simp [wMb, bf1] at this

/-- `struct uw { unsigned char x; unsigned : 8; unsigned char y; }`: on
x86-64, `x` at 0, the unnamed bit-field's 8 bits byte 1 (the frontend's
layout, `SemTestsStructAbiFrontend.frontend_unnamed_bitfield`), `y` at 2. -/
def uwComp : Composite :=
  { tag := some "uw", isUnion := false,
    members := #[{ name := some "x", type := .mk (.int .uchar) {} none, offset := 0, align := 1 },
      { name := none, type := uintTy, offset := 1, align := 4,
        bitField := some { unitOffset := 1, unitSize := 1, bitPos := 0, width := 8, «signed» := false } },
      { name := some "y", type := .mk (.int .uchar) {} none, offset := 2, align := 1 }],
    size := 3, align := 1, complete := true, hasFlexibleArray := false, packed := false }

/-- An unnamed bit-field's bytes are padding (C17 6.7.2.1p12), so a
store of the structure may change them (6.2.6.1p6, `PadStore`): byte 1
of `struct uw` is padding, unlike byte 0 of `struct w` (`pad_at_bitfield`),
which a named bit-field's bit is in. -/
theorem pad_at_unnamed_bitfield : PadAt T (cs2.push uwComp) #[] (.composite 13) 1 := by
  refine .comp rfl (by show 1 < 3; decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_)
  all_goals
    have hmb' : mb ∈ uwComp.members.toList := Array.mem_def.1 hmb
    simp only [uwComp, List.mem_cons, List.not_mem_nil, or_false] at hmb'
    rcases hmb' with rfl | rfl | rfl <;> simp [memberCovers] at hc <;>
      first | omega | (have := hc _ rfl; first | omega | exact absurd this (by decide))

/-- The table entry 0 as an incomplete `enum E`. -/
def esI : Array EnumInfo := #[{ esE[0]! with enumerators := #[], complete := false }]

/-- A structure with a member of an enumerated type without a size (an
incomplete entry, `esI`, or no entry, `#[]`) is not laid out
(`LaidOut`): its padding layout is unknown, so no rule stores it
whole. -/
theorem pad_store_enum_incomplete_out (es : Array EnumInfo) (hes : es = #[] ∨ es = esI) (bs bs' : List AByte) :
    ¬ PadStore T cs2 es (.composite 11) bs bs' := by
  rintro ⟨hl, -⟩
  cases hl with
  | comp hd hs _ =>
    rw [show cs2[11]? = some eComp from rfl] at hd; cases hd
    have := hs { name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 } (by simp [eComp]) rfl
      (fun _ h => by cases h)
    rcases hes with rfl | rfl <;> exact absurd this (by decide)
  | leaf h _ => exact h 11 rfl

/-- A member of a complete enumerated type has its compatible type's
storage (`layoutSize`, C17 6.7.2.2p4): `enum E { A }`, compatible with
`unsigned int`, takes four bytes, so `LaidOut`'s size condition holds
for `struct e`'s member `e`. -/
theorem layoutSize_enum_member : layoutSize T cs2 esE (.enum 0) = some 4 := by decide

def bsU : List AByte := [.int 7, .undef] ++ List.replicate 14 (.int 7)

def bsF : List AByte := [.int 7, .frag (.blk 0 0 .whole) 0] ++ List.replicate 14 (.int 7)

/-- Nor is a pointer fragment in padding: a kept padding byte must be an
integer byte (`PadStore`), and a fragment is not one. -/
theorem pad_store_no_frag : ¬ PadStore T cs2 #[] (.composite 0) bsF bsF := by
  rintro ⟨_, _, h⟩
  rcases h 1 _ _ rfl rfl with ⟨-, h⟩ | ⟨-, v, h⟩
  · obtain ⟨v, hv⟩ := h pad_at_padding.1; cases hv
  · cases h

/-- Any byte `x` at the padding byte 1 of a `struct pt` may be stored as
0, the other bytes as they are. -/
theorem padStore_byte1 (x : AByte) :
    PadStore T cs2 #[] (.composite 0) ([.int 7, x] ++ List.replicate 14 (.int 7))
      ([.int 7, .int 0] ++ List.replicate 14 (.int 7)) := by
  refine ⟨laidOut_flat rfl rfl, rfl, fun i b b' h1 h2 => ?_⟩
  by_cases hi : i = 1
  · subst hi; cases h2; exact .inr ⟨pad_at_padding.1, 0, rfl⟩
  · have heq : ([.int 7, x] ++ List.replicate 14 (.int 7) : List AByte)[i]? =
        ([.int 7, .int 0] ++ List.replicate 14 (.int 7) : List AByte)[i]? := by
      rcases i with _ | _ | i
      · rfl
      · exact absurd rfl hi
      · rfl
    rw [heq, h2] at h1; cases h1
    refine .inl ⟨rfl, fun _ => ⟨7, ?_⟩⟩
    rcases i with _ | _ | i
    · cases h2; rfl
    · exact absurd rfl hi
    · have := List.mem_of_getElem? (show (List.replicate 14 (.int 7 : AByte))[i]? = some b from h2); simpa using this

/-- A copy's indeterminate padding byte is not stored as such: it takes
an unspecified (readable) value (C17 6.2.6.1p6). -/
theorem pad_store_fills :
    ¬ PadStore T cs2 #[] (.composite 0) bsU bsU ∧ PadStore T cs2 #[] (.composite 0) bsU ([.int 7, .int 0] ++ List.replicate 14 (.int 7)) := by
  refine ⟨fun ⟨_, _, h⟩ => ?_, padStore_byte1 _⟩
  rcases h 1 .undef .undef rfl rfl with ⟨-, h⟩ | ⟨-, v, h⟩
  · obtain ⟨v, hv⟩ := h pad_at_padding.1; cases hv
  · cases h

theorem exposeFrags_ints {m : Mem} : ∀ {bs : List AByte}, (∀ b ∈ bs, ∃ v, b = .int v) → Mem.ExposeFrags m bs m
  | [], _ => .nil
  | _ :: _, h => by
    obtain ⟨v, rfl⟩ := h _ (List.mem_cons_self ..)
    exact .other (fun _ _ h => nomatch h) (exposeFrags_ints fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem abiBytes_ints {m : Mem} : ∀ (vs : List (BitVec 8)), AbiBytes m (vs.map .int) vs
  | [] => .nil
  | _ :: vs => .cons (.inl rfl) (abiBytes_ints vs)

/-- A structure passed to the environment is the parameter object it
initialises, so its padding takes unspecified values (C17 6.2.6.1p6,
6.5.2.2p4): with `0xA5` written to `struct pt`'s padding byte 1 through
a character type, the environment may see 0 there. -/
theorem toAbi_agg_pad_any :
    ToAbi T cs2 #[] Mem.empty (.composite 0) (.agg ([.int 7, .int 0xA5] ++ List.replicate 14 (.int 7))) Mem.empty
      (.agg ([7, 0] ++ List.replicate 14 7)) := by
  have h := abiBytes_ints (m := Mem.empty) ([7, 0] ++ List.replicate 14 7)
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate] at h
  exact .agg rfl (padStore_byte1 _) (exposeFrags_ints (by simp)) h

/-! ### Entry and initialisation -/

def ptVar : LocalVar := { name := "p", type := ptTy, align := 8, loc := default }
def ptParam : Param := { var := ptVar, incoming := ptTy }

/-- The block `Mem.alloc` makes in the empty memory. -/
def allocBlk (n al : Nat) (k : BlockKind) (ty : DeclTy) : Block :=
  { size := n, align := al, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := k, owner := .unit, ty }

/-- A `struct pt` parameter: its 16-byte object, block 0, holds the
bytes the argument's store writes (`PadStore`). -/
theorem bind_agg_param (a' : Act) (m' : Mem) (bs : List BlockId) (h : BindParams L X.act Mem.empty [ptParam] [.agg ones] a' m' bs) :
    bs = [0] ∧ ∃ ws, PadStore T cs2 #[] ptTy.ty ones ws ∧
      m'.blocks 0 = some (Mem.setBytes (allocBlk 16 8 (.object true) (L.declTy X.act.unit ptTy)) 0 ws) := by
  cases h with
  | cons _ hacc =>
    have e : ∀ es, accessOf L.target es ptParam.var.type = none := fun _ => rfl
    rw [e] at hacc; cases hacc
  | consFlt _ _ _ _ hty => cases hty
  | consAgg _ _ hn _ _ hps hi hrest =>
    have e : objSize L.target (L.comps X.act.unit) (L.enums X.act.unit) ptParam.var.type.ty = some 16 := rfl
    rw [e] at hn; cases hn
    cases hrest
    cases hi with
    | mk hr hb _ =>
      cases hr
      simp only [Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      exact ⟨rfl, _, hps, by simp [Mem.update, Mem.commit, Mem.alloc, Mem.empty]; rfl⟩

/-- The placement at 4096 of one block allocated in the empty memory. -/
theorem consistent_alloc (n al : Nat) (ty : DeclTy) (k : BlockKind) (hal : 4096 % al = 0) (hn : 4096 + n ≤ Mem.addrBound) :
    (Mem.empty.alloc n al ty k .unit false).1.Consistent (fun _ => 4096) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [Mem.alloc, Mem.update, Mem.empty] at hc⟩
  · by_cases h0 : b = 0 <;> simp [Mem.alloc, Mem.update, Mem.empty, h0] at hb
    subst hb; exact Block.placed_of_le hal (by show 0 < 4096; decide) hn fun _ h => by cases h
  · by_cases h0 : b = 0 <;> by_cases h1 : b' = 0 <;> simp [Mem.alloc, Mem.update, Mem.empty, h0, h1] at hb hb'
    subst h0; subst h1; exact absurd rfl hne

/-- Binding a `struct pt` argument to its parameter is defined: the
parameter is allocated (block 0) and holds the argument's bytes. -/
theorem bind_agg_param_ok : ∃ a' m', BindParams L X.act Mem.empty [ptParam] [.agg ones] a' m' [0] :=
  ⟨_, _, .consAgg (c := 0) (n := 16) rfl pt_novol rfl (by decide) ⟨_, consistent_alloc 16 8 _ _ rfl (by decide)⟩
    (padStore_refl (laidOut_flat rfl rfl) ones_def) (.mk (.blk rfl rfl rfl (by decide) fun pl hc => by
      have := (hc.1.1 0 _ rfl).1; simpa [Mem.locOf, Mem.alloc, Mem.empty] using this) rfl rfl) .nil⟩

def vsVar : LocalVar := { name := "v", type := vsTy, align := 4, loc := default }
def vsParam : Param := { var := vsVar, incoming := vsTy }

/-- Not so a `struct vs { volatile int v; }` argument: the parameter is
assigned the argument (C11 6.5.2.2p4), a whole store that would access
the volatile member, and no rule binds it (`BindParams.consAgg`); a call
into such a function is outside the domain (`VolAggParams`). -/
theorem bind_vol_member_param (a' : Act) (m' : Mem) (bs : List BlockId) :
    ¬ BindParams L X.act Mem.empty [vsParam] [.agg [.int 1, .int 0, .int 0, .int 0]] a' m' bs := by
  intro h
  cases h with
  | cons _ hacc =>
    have e : ∀ es, accessOf L.target es vsParam.var.type = none := fun _ => rfl
    rw [e] at hacc; cases hacc
  | consFlt _ _ _ _ hty => cases hty
  | consAgg _ hv =>
    exact hv (.member (c := 6) (i := 0) (mb := { name := some "v", type := vintTy, offset := 0, align := 4 }) rfl rfl
      (.here rfl) (.inl rfl))

theorem vol_agg_params : VolAggParams cs2 { params := #[vsParam], locals := #[], body := .null } :=
  ⟨vsParam, by simp, ⟨6, rfl⟩, ⟨6, rfl⟩,
    .member (c := 6) (i := 0) (mb := { name := some "v", type := vintTy, offset := 0, align := 4 }) rfl rfl (.here rfl) (.inl rfl)⟩

def sLv : LocalVar := { name := "s", type := ptTy, align := 8, loc := default }
def sAct : Act :=
  { unit := 0, fn := default, body := { params := #[], locals := #[sLv], body := .null },
    locals := fun x => if x = "s" then some 0 else none, va := none }

/-- `struct pt s = e;`: the object is not zeroed before `e` is evaluated
(`wholeInit`, `Step.initS`), so that `e` may read the value a jump back
to before the declaration left in `s` (C17 6.2.4p6, 6.7.9p13). -/
theorem init_whole_no_zero (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (ev : Option Event)
    (s' : State) (h : Step L E log (.stmt (.init "s" #[.store #[] (rd ptTy)]) k sAct stk mPt) ev s') :
    s' = .stmt .null (.initRest 0 ptTy [.store #[] (rd ptTy)] k) sAct stk mPt := by
  have hlv : sAct.localVar "s" = some sLv := rfl
  cases h with
  | initS hb hl _ =>
    rw [hlv] at hl; cases hl
    simp only [sAct, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
  | initAgg _ _ _ hw => cases hw

/-- And the initialisation starts: `Step.initS` takes it to `initRest`
with the memory unchanged. -/
theorem init_whole_starts (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step L E log (.stmt (.init "s" #[.store #[] (rd ptTy)]) k sAct stk mPt) none
      (.stmt .null (.initRest 0 ptTy [.store #[] (rd ptTy)] k) sAct stk mPt) :=
  .initS (lv := sLv) rfl rfl (.inr rfl)

/-- The initialisation `const struct pt t = s;` of block 0 by a value: its
bytes are stored (`Step.initAggV`). -/
theorem init_agg_value (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    ∃ m', Step L E log (.expr (.val (.agg ones) []) (.init 0 0 ptTy) k X.act stk (mPt (.object false)))
      none (.stmt .null k X.act stk m') :=
  ⟨_, .initAggV (c := 0) (n := 16) (al := 8) rfl pt_novol rfl rfl (padStore_refl (laidOut_flat rfl rfl) ones_def)
    (.mk (.blk rfl rfl rfl (by decide) (al8 16 _ 8 (Nat.dvd_refl 8))) rfl rfl)⟩

/-- A floating callback parameter is read from an SSE value (`OfAbi.f64`):
a structure's bytes there are not readable. -/
theorem readable_flt_agg (m : Mem) : ¬ ∃ m₁ vs, OfAbiList T cs2 #[] m [.float .double] [.agg []] m₁ vs := by
  rintro ⟨_, _, h⟩
  cases h with
  | cons h _ => cases h

/-! ### Outbound steps with the unit's table -/

def zeros4 : List AByte := (List.replicate 4 (0 : BitVec 8)).map .int

theorem abiBytes_length {m : Mem} : ∀ {bs : List AByte} {vs : List (BitVec 8)}, AbiBytes m bs vs → vs.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [abiBytes_length h]

theorem toAbi_u1 (m : Mem) : ToAbi L2u.target (L2u.comps 1) (L2u.enums 1) m (.composite 0) (.agg zeros4) m (.agg (List.replicate 4 0)) :=
  .agg rfl (padStore_refl (laidOut_flat rfl rfl) (by simp [zeros4])) (exposeFrags_ints (by simp [zeros4])) (abiBytes_ints _)

/-- Unit 1's `union u` (4 bytes) passed to the environment: its bytes,
with unit 1's table; with unit 0's, where composite 0 is the 16-byte
`struct pt`, 4 bytes are no such value. -/
theorem toAbi_agg_unit1 (m : Mem) :
    ToAbiList L2u.target (L2u.comps 1) (L2u.enums 1) m [(.composite 0, .agg zeros4)] m [.agg (List.replicate 4 0)] ∧
      ¬ ∃ m' as, ToAbiList L2u.target (L2u.comps 0) (L2u.enums 0) m [(.composite 0, .agg zeros4)] m' as := by
  refine ⟨.cons (toAbi_u1 m) .nil, ?_⟩
  rintro ⟨m', as, h⟩
  cases h with
  | cons h _ =>
    cases h with
    | agg hn hps _ hb =>
      have e : objSize L2u.target (L2u.comps 0) (L2u.enums 0) (.composite 0) = some 16 := rfl
      rw [e] at hn
      have h1 := abiBytes_length hb
      have h2 := hps.2.1
      simp [zeros4] at hn h1 h2; omega

/-- An external call made from unit 1 passes the `union u` argument
with unit 1's table (`CallStep.external`). -/
theorem extCall_agg_step (E : EnvSpec) (log : List Event) {e e' : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m m₂ m₃ : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {kids : List RExpr} {p : Ptr} {fps : List Footprint} {b : BlockId} {blk : Block} {sym : String} {h : Nat} {t : FunType}
    {knr : Bool} (ha : a.unit = 1) (hargs : args.toList.map (·.ty.ty) = [.composite 0])
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.agg zeros4], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK L2u E m a.unit sym fty (args.toList.map (·.ty.ty)) [.agg zeros4] h t knr)
    (hr : noAbiTy L2u.target fty.ret.ty = false) (hpar : t.params.length = 1)
    (hpre : (E.contract sym).pre .c17 (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt L2u.target (L2u.comps 1) (L2u.enums 1) [.composite 0] [.agg zeros4]) m₃.sharedView)
    (hcl : m.ExposeClosure [.agg zeros4] m₂) (hrs : m₂.RevealShared m₃)
    (hrm : retInMem L2u.target (L2u.comps a.unit) (L2u.enums a.unit) fty.ret.ty = false) :
    CallStep L2u E log e c k a stk m (some (.extCall sym [.agg (List.replicate 4 0)] 0))
      (.wait (.pending sym [.agg (List.replicate 4 0)] [] fty.ret e' c k a :: stk) (m₃.recordExt sym h ⟨a.unit, fty, args.toList.map (·.ty.ty), [.agg zeros4]⟩).pushView) :=
  .external hp hv hnc hn hb hal hk hx hr (by rw [hargs, hpar]; rintro ⟨_, h, _⟩; simp at h) (by rw [ha, hargs]; exact hpre)
    (by rw [ha, hargs]; exact (toAbi_agg_unit1 m).1) rfl hcl hrs hrm

/-- A function of unit 1 returning a `union u` to the environment, from
a return state given as a premise, returns its four bytes with unit 1's
table (`Step.retOut`). The state is synthetic: no call in reaches it,
since `DefCovered` refuses a definition with a union result; it has no
result object (`hd`), as `retInMem` puts no union in memory. -/
theorem retOut_agg_step (E : EnvSpec) (log : List Event) {k : Cont} {a : Act} {stk : List Frame} {m m₃ m₄ : Mem}
    {sn : Snapshot}
    (ha : a.unit = 1) (hrt : a.fn.type.ret.ty = .composite 0)
    (hn : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') (hd : a.resDest = none)
    (hcl : (m.freeAll k.scopes).ExposeClosure [.agg zeros4] m₃) (hrs : m₃.RevealShared m₄) (hsn : m₄.SnapOK sn) :
    Step L2u E log (.ret (.agg zeros4) k a stk m) (some (.retOut (some (.agg (List.replicate 4 0))) sn))
      (.wait (recordEv stk (.retOut (some (.agg (List.replicate 4 0))) (Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet) :=
  .retOut hn hd (by rw [ha, hrt]; exact .val (toAbi_u1 m)) hcl hrs hsn

/-! ### Unknown layouts are outside the domain, not undefined -/

def eTy : QualType := .mk (.composite 11) {} none

/-- A whole assignment of a structure with a member of an enumerated type
without a size (an incomplete table entry, or none:
`pad_store_enum_incomplete_out`) is no node on structure values
(`AggNodeIn`), so
`Step.exprAggUB` does not make it undefined (unless its value is the
missing value of a call, `assign_enum_missing_wrong`); nor do the call,
callback, initialisation and return rules (`AggsLaidOut`): it is outside
the domain. -/
theorem enum_struct_out (es : Array EnumInfo) (hes : es = #[] ∨ es = esI) (r : Ast.Expr) (bs : List AByte) :
    ¬ AggNodeIn T cs2 es (.assign (lv eTy) r) eTy [.loc (.blk 0 0 .whole) [], .val (.agg bs) []] ∧
      ¬ AggsLaidOut T cs2 es [eTy.ty] := by
  have hno : ¬ LaidOut T cs2 es (.composite 11) := fun hl => by
    exact pad_store_enum_incomplete_out es hes [] [] ⟨hl, rfl, fun _ _ _ h => by simp at h⟩
  refine ⟨fun h => ?_, fun h => hno (h _ (List.mem_singleton_self _) 11 rfl)⟩
  rcases h.2.2 with ⟨-, -, hl⟩ | ⟨_, hm⟩
  · exact hno hl
  · simp at hm

/-- A call whose callee is not a live function (here, in the empty
memory, none is) is undefined whatever its arguments' layouts: the
exemption of unknown layouts covers only calls that could otherwise be
made (`CallReady`, `Step.callUB`). -/
theorem callUB_dead_callee (E : EnvSpec) (log : List Event) {e fn args fty gen ty kids r' e' c k a stk}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e') (ho : ¬ FltCallOut L E log a.unit Mem.empty args fty kids)
    (hk : ∀ k ∈ kids, k.done.isSome) (hc : ¬ ∃ l s, CallStep L E log e c k a stk Mem.empty l s) (hrw : e.rmwOpen = false) :
    Step L E log (.expr e c k a stk Mem.empty) none .wrong :=
  .callUB hp ho (fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩ => by simp [Mem.empty] at hb)
    ⟨Or.inr fun ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ => by simp [Mem.empty] at hb,
      fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩ => by simp [Mem.empty] at hb⟩ hk hc (by simp [hrw])

/-- So is a call to a live definition through an incompatible function
type, `((void (*)(struct S))g)(s)` for `void g(int)` (C11 6.5.2.2p9),
whatever the layout of `struct S`: the call is not `CallReady`. -/
theorem callUB_incompat (E : EnvSpec) (log : List Event) {e fn args fty gen ty kids r' e' c k a stk m p vs fps b blk u sym d body}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e') (ho : ¬ FltCallOut L E log a.unit m args fty kids)
    (hk : ∀ k ∈ kids, k.done.isSome) (hc : ¬ ∃ l s, CallStep L E log e c k a stk m l s)
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk)
    (hkind : blk.kind = .function (some u) sym) (hd : L.funDefIn u sym = some (d, body))
    (hi : ¬ L.CompatTy u a.unit (.function d.type) (.function fty)) (hne : ¬ IntEnumCall L a.unit m args fty kids)
    (hrw : e.rmwOpen = false) :
    Step L E log (.expr e c k a stk m) none .wrong := by
  refine .callUB hp ho ?_ ⟨Or.inr ?_, hne⟩ hk hc (by simp [hrw])
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, hc', -⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkind] at hk'; cases hk'
    rw [hd] at hd'; cases hd'
    exact hi hc'
  rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
  rw [hv] at hv'; cases hv'
  rw [hn] at hn'; cases hn'
  rw [hb] at hb'; cases hb'
  rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', hc', -⟩
  · rw [hkind] at hk'; cases hk'
  · rw [hkind] at hk'; cases hk'
    rw [hd] at hd'; cases hd'
    exact hi hc'

/-- So is a call with the missing value of a call among its arguments
(`sink(make())`, `make` falling off its end, C11 6.9.1p12), whatever the
layouts: the call is not `CallReady`. -/
theorem callUB_missing_arg (E : EnvSpec) (log : List Event) {e fn args fty gen ty kids r' e' c k a stk m p vs fps}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e') (ho : ¬ FltCallOut L E log a.unit m args fty kids)
    (hk : ∀ k ∈ kids, k.done.isSome) (hc : ¬ ∃ l s, CallStep L E log e c k a stk m l s)
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hvoid : .void ∈ vs) (hrw : e.rmwOpen = false) :
    Step L E log (.expr e c k a stk m) none .wrong := by
  refine .callUB hp ho ?_ ⟨Or.inr ?_, ?_⟩ hk hc (by simp [hrw])
  · rintro ⟨p', vs', fps', -, -, -, -, -, -, -, hv', -, -, -, -, hpass, -⟩
    rw [hv] at hv'; cases hv'
    exact (hpass _ hvoid).2 rfl
  · rintro ⟨p', vs', fps', -, -, -, hv', -, -, -, -, hpass, -⟩
    rw [hv] at hv'; cases hv'
    exact (hpass _ hvoid).1 rfl
  rintro ⟨p', vs', fps', -, -, -, -, -, -, -, hv', -, -, -, -, hpass, -⟩
  rw [hv] at hv'; cases hv'
  exact (hpass _ hvoid).1 rfl

/-! ### Receiving a trap representation, then reading it -/

def bcTy : QualType := .mk (.composite 4) {} none
def fcallBc : Ast.Expr := .mk (.var (.local "f")) bcTy .rvalue default

/-- The second half of C17 6.2.6.1p5–p6: a `struct bc` holding the byte 2
in its `_Bool` member crosses the boundary (`ofAbi_agg_bool_any`), but
selecting the member, `f().b`, is undefined: it is a node on structure
values with no step (`Mem.Decode.bool`), so `Step.exprAggUB` takes it to
`.wrong`. -/
theorem member_bool_trap_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.op (.member fcallBc 4 0) boolTy [.val (.agg [.int 2, .int 0]) []]) c k X.act stk (mObj 24))
      none .wrong := by
  refine .exprAggUB (r' := .val .void []) .here (fun k hk => by simp at hk; subst hk; rfl)
    ⟨rfl, { name := some "b", type := boolTy, offset := 0, align := 1 }, rfl, .inl ⟨rfl, .inl rfl⟩⟩ .refl ?_
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memberVal hm _ hacc _ hd =>
    simp [memberOf, X, L, Linked.comps, P, cs2, cs, bcComp] at hm; subst hm
    simp [accessOf, L, boolTy] at hacc; obtain ⟨rfl, rfl⟩ := hacc
    cases hd with
    | bool he hi hv =>
      cases he with
      | other _ he' =>
        cases he'
        simp [Mem.intBytes, Mem.intByte, Chunk.size] at hi; subst hi; simp at hv
    | indet _ _ he hi =>
      cases he with
      | other _ he' =>
        cases he'
        simp [Mem.intBytes, Mem.intByte, Chunk.size] at hi
  | memberValAgg hm _ hc =>
    simp [memberOf, X, L, Linked.comps, P, cs2, cs, bcComp] at hm; subst hm; cases hc

/-- `const struct pt t[2]`, as `mPt2 (.object false)`'s block has it. -/
def pt2C : DeclTy := L.declTy 0 (fxArr (ptQ (.object false)) 2)

/-- `const struct pt t[2] = { s };` writes the value's 16 bytes into
`t[0]`, at offset 0 of block 0, and leaves the bytes past the structure
(16 to 23 shown) as they were (`Step.initAggV`, `Mem.InitAgg`). -/
theorem init_agg_value_bytes (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.val (.agg ones) []) (.init 0 0 ptTy) k X.act stk (mPt2 (.object false)))
      none (.stmt .null k X.act stk (((mPt2 (.object false)).commit (.blk 0 0 .whole) true).update 0
        (Mem.setBytes (objWith 32 (.object false) (.int 7) pt2C) 0 ones))) ∧
    Mem.getBytes (Mem.setBytes (objWith 32 (.object false) (.int 7) pt2C) 0 ones) 0 24 =
      ones ++ List.replicate 8 (.int 7) :=
  ⟨.initAggV (c := 0) (n := 16) (al := 8) rfl pt_novol rfl rfl (padStore_refl (laidOut_flat rfl rfl) ones_def)
    (.mk (.blk rfl rfl rfl (by decide) (al8 32 _ 8 (Nat.dvd_refl 8))) rfl rfl), by decide⟩

/-- The block of `volatile struct b o` (12 bytes, all volatile). -/
def mVb : Mem :=
  mem1 (objWith 12 (.object true) (.int 7) (L.declTy 0 (.mk (.composite 8) { volatile := true } none)))

/-- `volatile struct b o = { .s = v };`: the member `s` has volatile type
(C17 6.5.2.3p3) though its declared type has no qualifier, so its store
enters the frame of a `volatile struct a` (`inheritVol`,
`Step.initStore`). There, once `v` is evaluated, a successful write of
the structure value is ruled out (`Step.initAggV` asks no volatile part,
`VolIn`). -/
theorem init_vol_outer_member_inherits (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame)
    (e : Ast.Expr) :
    Step L E log (.stmt .null (.initRest 0 (.mk (.composite 8) { volatile := true } none)
      [.store #[.member 8 0] e] k) X.act stk mVb) none
      (.expr (.src e) (.init 0 0 (.mk (.composite 7) { volatile := true } none))
        (.initRest 0 (.mk (.composite 8) { volatile := true } none) [] k) X.act stk mVb) :=
  .initStore (off := 0) (sty := .mk (.composite 7) {} none) rfl

/-- The missing value of a call (`.void`) in the `volatile struct a`
frame of `init_vol_outer_member_inherits` is undefined
(`Step.initAggUB`, C17 6.9.1p12): only the missing value has that rule
in a frame with a volatile part. -/
theorem init_vol_outer_member_void_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame)
    (fp : Footprint) :
    Step L E log (.expr (.val .void fp) (.init 0 0 (.mk (.composite 7) { volatile := true } none)) k X.act stk mVb)
      none .wrong :=
  .initAggUB (c := 7) (n := 8) (al := 4) rfl (.inl rfl) rfl rfl (fun ⟨_, _, _, h, _⟩ => by cases h)

/-- **But its value may be evaluated early** (`Step.initEarly`, C17
6.7.9p23): only the store's write has no rule, and an evaluation that
ends the execution first (`(exit(0), v)`) never reaches it. Here a
second store to `s` is pending after a first one, with no range
temporary. -/
theorem init_vol_outer_member_early (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame)
    (e₁ e₂ : Ast.Expr) (hr : ¬ RangeTemp [.store #[.member 8 0] e₁, .store #[.member 8 0] e₂])
    (hc : convAtWrite e₂ = false) :
    Step L E log (.stmt .null (.initRest 0 (.mk (.composite 8) { volatile := true } none)
      [.store #[.member 8 0] e₁, .store #[.member 8 0] e₂] k) X.act stk mVb) none
      (.expr (.src e₂) (.initHold 0 (.mk (.composite 8) { volatile := true } none)
        [.step (.store #[.member 8 0] e₁)] #[.member 8 0] e₂ []) k X.act stk mVb) :=
  .initEarly (pre := [.store #[.member 8 0] e₁]) (post := []) rfl
    (.inl ⟨_, _, rfl⟩) hr (fun h => absurd h (by rw [hc]; decide))

/-- A structure initialised by the missing value of a call
(`const struct pt s = f();`, `f` falling off its end) is undefined (C11
6.9.1p12, `Step.initAggUB`). -/
theorem init_agg_missing_wrong (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.val .void []) (.init 0 0 ptTy) k X.act stk (mPt (.object false))) none .wrong :=
  .initAggUB (c := 0) (n := 16) (al := 8) rfl (.inr ⟨pt_novol, laidOut_flat rfl rfl⟩) rfl rfl
    fun ⟨_, _, _, h, _⟩ => nomatch h

def ones8 : List AByte := List.replicate 8 (.int 1)

theorem a_novol : ¬ VolIn cs2 aTy := by
  intro h
  cases h with
  | here h => exact absurd h (by decide)
  | elem h => cases h
  | member h hm hv _ =>
    rename_i c i mb _
    cases h
    rcases i with _ | _ | i <;> simp [memberOf, cs2, cs, aComp] at hm <;> subst hm <;>
      exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv

/-- `const struct a o[3]` (24 bytes). -/
def a3C : DeclTy := L.declTy 0 (fxArr (.mk (.composite 7) { const := true } none) 3)

/-- The initialisation of a `struct a` subobject at offset 8 of block 0
(`[1] = v` of `const struct a o[3]`, whose `o[1]` is there) writes bytes 8 to 15 and
leaves bytes 0 to 7 and 16 to 23 as they were (`Mem.InitAgg` at the
subobject's offset). -/
theorem init_agg_offset_bytes (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.val (.agg ones8) []) (.init 0 8 aTy) k X.act stk (mObj 24 (.object false) a3C))
      none (.stmt .null k X.act stk (((mObj 24 (.object false) a3C).commit (.blk 0 8 .whole) true).update 0
        (Mem.setBytes (objWith 24 (.object false) (.int 7) a3C) 8 ones8))) ∧
    Mem.getBytes (Mem.setBytes (objWith 24 (.object false) (.int 7) a3C) 8 ones8) 0 24 =
      Mem.getBytes (objWith 24 (.object false) (.int 7) a3C) 0 8 ++ ones8 ++ List.replicate 8 (.int 7) :=
  ⟨.initAggV (c := 7) (n := 8) (al := 4) rfl a_novol rfl rfl
    (padStore_refl (laidOut_flat rfl rfl) fun b hb => by simp [ones8] at hb; exact ⟨1, hb⟩)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 8 4 rfl (by decide) (by decide))) rfl rfl), by decide⟩

/-! ### An internal call with a structure argument -/

/-- `p` of `struct pt`, and its lvalue conversion. -/
def pLv : Ast.Expr := .mk (.var (.local "p")) ptTy .lvalue default
def pRead : Ast.Expr := .mk (.conv .lvalue pLv false false []) ptTy .rvalue default

/-- `struct pt h(struct pt p) { return p; }` of unit 0. -/
def hBody : FunctionBody := { params := #[ptParam], locals := #[], body := .ret (some pRead) }
def hTy : FunType := .mk ptTy [ptTy] false true
def hF : FunctionDecl := { VerifiedCC.C.SemTests.fd "h" .external .external (some hBody) with type := hTy }

def Lh : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with functions := #[hF] }] }

/-- `h` as block 0. -/
def hMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "h") .unit none false) else none, next := 1,
    clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `h(t)` for a `struct pt t` already read. -/
def hCall : ExprNode := .call (.mk (.var (.global "h")) (.mk (.pointer (.mk (.function hTy) {} none)) {} none) .rvalue default)
  #[.mk (.var (.local "t")) ptTy .rvalue default] hTy false

/-- Entries 0 of unit 0, related to themselves. -/
def r00 : Nat → Nat → Bool := fun a b => a == 0 && b == 0

theorem lh_compat {t₁ t₂ : CType} (h : tyCompatIn r00 (Lh.enumRel 0 0) t₁ t₂ = true) : Lh.CompatTy 0 0 t₁ t₂ :=
  ⟨r00, fun a b hr => by
    simp [r00] at hr; obtain ⟨rfl, rfl⟩ := hr
    exact ⟨ptComp, ptComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩,
   fun _ a b hr => by simp [r00] at hr; omega, h⟩

/-- A call of `h` (`h(t)`) from unit 0 with a `struct pt` value steps into its
body (`CallStep.internal`): the parameter `p` is allocated (block 1) and
holds the argument's 16 bytes (`BindParams.consAgg`). -/
theorem call_agg_internal (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m', Step Lh E log (.expr (.op hCall ptTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.agg ones) []]) c k X.act stk hMem)
        none (.stmt hBody.body (.endBlock [1] .stop) a' (.internal (.hole []) c k X.act :: stk) m') ∧
      a'.locals "p" = some 1 ∧ (m'.blocks 1).map (Mem.getBytes · 0 16) = some ones := by
  have hs : VerifiedCC.C.SemTestsR1.Small hMem := by
    refine ⟨fun b blk hb => ?_, rfl⟩
    simp only [hMem] at hb
    split at hb
    · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
    · cases hb
  have h₁ := VerifiedCC.C.SemTestsR1.small_alloc hMem 16 8 (Lh.declTy 0 ptTy) hs (by decide) (by decide) (by decide)
  refine ⟨_, _, .call (VerifiedCC.C.SemTestsR1.noExprConflict_vals _ _ _ (by simp))
    (.internal (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "h") .here rfl
      (VerifiedCC.C.SemTestsR1.noConflict_empty [[], []] (by simp)) rfl rfl rfl rfl rfl rfl
      (lh_compat (by decide)) (.cons (.inl (lh_compat (by decide))) .nil) (by simp [Passable, Val.Indet]) rfl rfl
      (.consAgg (c := 0) (n := 16) rfl pt_novol rfl (by decide) ⟨_, VerifiedCC.C.SemTestsR1.small_consistent _ h₁⟩
        (padStore_refl (laidOut_flat rfl rfl) ones_def)
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil)) rfl,
    rfl, by decide⟩

/-- `int h(struct pt p, ...) { return 0; }` of unit 0: a variadic
definition with a named structure parameter. -/
def vgBody : FunctionBody := { params := #[ptParam], locals := #[], body := .ret none }
def vgTy : FunType := .mk intTy [ptTy] true true
def vgF : FunctionDecl := { VerifiedCC.C.SemTests.fd "h" .external .external (some vgBody) with type := vgTy }

def Lv : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with functions := #[vgF] }] }

theorem lv_compat {t₁ t₂ : CType} (h : tyCompatIn r00 (Lv.enumRel 0 0) t₁ t₂ = true) : Lv.CompatTy 0 0 t₁ t₂ :=
  ⟨r00, fun a b hr => by
    simp [r00] at hr; obtain ⟨rfl, rfl⟩ := hr
    exact ⟨ptComp, ptComp, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩,
   fun _ a b hr => by simp [r00] at hr; omega, h⟩

/-- **A named structure parameter of a variadic definition is outside the
domain** (`VaCallOut`): `h(t, 5)` for `int h(struct pt p, ...)` binds
`p` (`BindParams.consAgg`), but the named parameters have no `va_list`
layout (`vaFixed`: `vaWords` gives a structure none), so
`CallStep.internalVa` cannot enter it and the call is not undefined
(`Step.callUB` asks `¬ VaCallOut`), though C17 defines it. -/
theorem call_va_named_agg_out :
    VaCallOut Lv 0 hMem #[.mk (.var (.local "t")) ptTy .rvalue default, .mk (.intConst 5) intTy .rvalue default] vgTy
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.agg ones) [], .val (.int 5) []] := by
  have hs : VerifiedCC.C.SemTestsR1.Small hMem := by
    refine ⟨fun b blk hb => ?_, rfl⟩
    simp only [hMem] at hb
    split at hb
    · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
    · cases hb
  have h₁ := VerifiedCC.C.SemTestsR1.small_alloc hMem 16 8 (Lv.declTy 0 ptTy) hs (by decide) (by decide) (by decide)
  refine ⟨_, _, _, 0, _, _, 0, "h", vgF, vgBody, rfl, VerifiedCC.C.SemTestsR1.noConflict_empty [[], [], []] (by simp),
    rfl, rfl, rfl, ?_, rfl, rfl, rfl, lv_compat (by decide), .cons (.inl (lv_compat (by decide))) (.extra rfl),
    ⟨_, _, _, .consAgg (c := 0) (n := 16) rfl pt_novol rfl (by decide) ⟨_, VerifiedCC.C.SemTestsR1.small_consistent _ h₁⟩
        (padStore_refl (laidOut_flat rfl rfl) ones_def)
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil⟩,
    .inr (.inl (by decide))⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact ⟨by simp [Passable, Val.Indet], nofun⟩

/-- `struct o2 { volatile int x; struct vs inner; } y = { .x = 1, .inner =
make() };`: the stores are taken in order (`Step.initStore` takes only
the first step, C11 6.7.9p19), so the store of `inner`, a structure with
a volatile member, is not taken before the volatile store of `x`: no
step evaluates `make()` for a write of `inner` first (it may be evaluated
and held, `Step.initEarly`, its write still after `x`'s). -/
def o2Comp : Composite :=
  { tag := some "o2", isUnion := false,
    members := #[{ name := some "x", type := vintTy, offset := 0, align := 4 },
      { name := some "inner", type := vsTy, offset := 4, align := 4 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def Lo : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := cs2.push o2Comp }] }
def o2Ty : QualType := .mk (.composite 13) {} none

theorem init_vol_inner_waits (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (m : Mem)
    (e₁ e₂ : Ast.Expr) (s : State)
    (h : Step Lo E log (.stmt .null (.initRest 0 o2Ty [.store #[.member 13 0] e₁, .store #[.member 13 1] e₂] k) X.act
      stk m) none s) :
    s ≠ .expr (.src e₂) (.init 0 4 vsTy) (.initRest 0 o2Ty [.store #[.member 13 0] e₁] k) X.act stk m := by
  intro hs
  cases h with
  | initStore hsub =>
    have e : subobject Lo.target (Lo.comps X.act.unit) (Lo.enums X.act.unit) o2Ty [.member 13 0] = some (0, vintTy) := rfl
    rw [e] at hsub; cases hsub; simp at hs
  | _ => cases hs

/-! ### Structure variadic arguments to the environment -/

/-- `g(1, s)`, for `void g(int, ...)` reading it with
`va_arg(ap, struct pt)`, passes `struct pt s` as a variadic argument
(past the prototype's one parameter): `VarAggs`, so `CallStep.external` has no
step for it; a structure for the parameter itself is no variadic
argument. -/
theorem var_aggs_variadic :
    VarAggs 1 [.int .int, .composite 0] ∧ ¬ VarAggs 1 [.composite 0, .int .int] :=
  ⟨⟨_, by simp, 0, rfl⟩, by rintro ⟨_, h, _, rfl⟩; simp at h⟩

/-- Such a call, otherwise ready, is outside the domain, not undefined:
the guard of `Step.callUB` fails. -/
theorem var_aggs_not_ub (E : EnvSpec) (log : List Event) {u₀ m args fty kids}
    (hx : ExtVarAggs L E u₀ m args fty kids) (hr : CallReady L E log u₀ m args fty kids) :
    ¬ CallUBGuard L E log u₀ m args fty kids := by
  rintro ⟨⟨-, h, -⟩ | h, -⟩
  · exact h hx
  · exact h hr

/-- So is a ready call into a defined function with a parameter of
volatile-member structure type (`VolAggParams`): the guard of
`Step.callUB` fails. -/
theorem int_vol_agg_not_ub (E : EnvSpec) (log : List Event) {u₀ m args fty kids}
    (hx : IntVolAgg L m kids) (hr : CallReady L E log u₀ m args fty kids) :
    ¬ CallUBGuard L E log u₀ m args fty kids := by
  rintro ⟨⟨-, -, h, -⟩ | h, -⟩
  · exact h hx
  · exact h hr

/-- And a callback into such a function has no step to undefined
behaviour: it is outside the domain, as the definition is not covered
(`DefCovered`, which `Step.callInUB` needs). -/
theorem callIn_vol_agg_no_ub (E : EnvSpec) (log : List Event) {stk m f args ops lo top}
    (hv : ∀ m', CallInMem (E.area log) m ops m' →
      ∀ u d body, CallInTarget L m' f u d body → VolAggParams (L.comps u) body) :
    ¬ Step L E log (.wait stk m) (some (.callIn f args ops lo top)) .wrong := by
  intro h
  have key : ∀ m', CallInMem (E.area log) m ops m' → ∀ u d body, CallInTarget L m' f u d body →
      DefCovered L.target (L.comps u) (L.enums u) d.type body = true → False := by
    intro m' hm' u d body ht hc
    obtain ⟨q, hq, -, ⟨c, hc'⟩, -⟩ := hv m' hm' _ _ _ ht
    simp only [DefCovered, Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.2 q hq
    simp [hc', abiScalar, CType.nonAtomic] at this
  cases h with
  | callInUB _ ht hc hops _ _ => exact key _ (.inr hops) _ _ _ ht hc
  | envPlaceUB _ _ hr => obtain ⟨_, _, _, ht, hc, -⟩ := hr; exact key _ (.inl rfl) _ _ _ ht hc

/-! ### The missing value into a structure of unknown layout -/

theorem e_novol : ¬ VolIn cs2 eTy := by
  intro h
  cases h with
  | here h => exact absurd h (by decide)
  | elem h => cases h
  | member h hm hv _ =>
    rename_i c i mb _
    cases h
    rcases i with _ | _ | i <;> simp [memberOf, cs2, cs, eComp] at hm <;> subst hm <;>
      exact novol_scalar rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hv

/-- The block of `const struct e x` (8 bytes). -/
def mEc : Mem := mObj 8 (.object false) (L.declTy 0 (.mk (.composite 11) { const := true } none))

/-- `const struct e x = f();` with `f` falling off its end is undefined (C11
6.9.1p12), though `struct e`'s layout is unknown (an enumerated member):
no bytes are to be laid out (`Step.initAggUB`). -/
theorem init_enum_missing_wrong (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.val .void []) (.init 0 0 eTy) k X.act stk mEc) none .wrong :=
  .initAggUB (c := 11) (n := 8) (al := 4) rfl (.inl rfl) rfl rfl fun ⟨_, _, _, h, _⟩ => nomatch h

/-- So is the assignment `x = f()` (`AggNodeIn`, `Step.exprAggUB`). -/
theorem assign_enum_missing_node (r : Ast.Expr) :
    AggNodeIn T cs2 #[] (.assign (lv eTy) r) eTy [.loc (.blk 0 0 .whole) [], .val .void []] :=
  ⟨⟨11, rfl⟩, rfl, .inr ⟨[], by simp⟩⟩

/-- The block of `const struct vs s` (4 bytes, `v` volatile). -/
def mVs : Mem :=
  mem1 (objWith 4 (.object false) (.int 7) (L.declTy 0 (.mk (.composite 6) { const := true } none)))

/-- `const struct vs s = f();`, for `struct vs { volatile int v; }` and `f`
falling off its end, is undefined too (C11 6.9.1p12): the missing value
is used before any volatile store would be made (`Step.initAggUB`). -/
theorem init_vol_missing_wrong (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (.val .void []) (.init 0 0 vsTy) k X.act stk mVs) none .wrong :=
  .initAggUB (c := 6) (n := 4) (al := 4) rfl (.inl rfl) rfl rfl fun ⟨_, _, _, h, _⟩ => nomatch h

/-- So is the assignment `s = f()` (`AggNodeIn`, `Step.exprAggUB`). -/
theorem assign_vol_missing_node (r : Ast.Expr) :
    AggNodeIn T cs2 #[] (.assign (lv vsTy) r) vsTy [.loc (.blk 0 0 .whole) [], .val .void []] :=
  ⟨⟨6, rfl⟩, rfl, .inr ⟨[], by simp⟩⟩

/-- But not the assignment of a value to it: no node on structure values
(it would write the volatile member), outside the domain. -/
theorem assign_vol_value_out (r : Ast.Expr) (bs : List AByte) :
    ¬ AggNodeIn T cs2 #[] (.assign (lv vsTy) r) vsTy [.loc (.blk 0 0 .whole) [], .val (.agg bs) []] := by
  rintro ⟨-, -, ⟨-, hv, -⟩ | ⟨_, hm⟩⟩
  · exact hv (.member (c := 6) (i := 0) (mb := { name := some "v", type := vintTy, offset := 0, align := 4 }) rfl rfl
      (.here rfl) (.inl rfl))
  · simp at hm

/-- And `return p;` from `h`, whose result is not returned in memory (the
parameter's 16 bytes, read before its block dies), fills the caller's hole with the value while the parameter's
block is freed (`Step.retInternal`, C11 6.2.4p2): the value is the
bytes, not the object, so the caller's `h(t).x` reads them
(`member_val_agg_source`, `Red.memberVal`). -/
theorem ret_agg_internal (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) (a' : Act)
    (m' : Mem) (hrm : retInMem Lh.target (Lh.comps a'.unit) (Lh.enums a'.unit) a'.fn.type.ret.ty = false)
    (bs : List AByte := ones) :
    Step Lh E log (.ret (.agg bs) (.endBlock [1] .stop) a' (.internal (.hole []) c k X.act :: stk) m') none
      (.expr (.val (.agg bs) []) c k X.act stk (m'.freeAll (Cont.endBlock [1] .stop).scopes)) :=
  .retInternal hrm (by simp [Passable, Val.Indet]) .here

/-- A node with one operand, itself no node, has no conflict. -/
theorem noExprConflict_one (n : ExprNode) (ty : QualType) (k : RExpr)
    (hk : ∀ n' ty' kids' r' e', ¬ Plug k (.op n' ty' kids') r' e') : ¬ ExprConflict (.op n ty [k]) := by
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, hij, hi, hj, -⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here => rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj hij
  | kid hk' hp' =>
    rename_i i' _ _
    rcases i' with _ | i' <;> simp at hk'
    subst hk'; exact hk _ _ _ _ _ hp'

/-- `missing()`, of type `struct pt`, for the variadic argument below. -/
def missingE : Ast.Expr :=
  .mk (.call (.mk (.var (.global "missing")) intTy .rvalue default) #[] (.mk ptTy [] true false) false) ptTy .rvalue default

/-- In `SemTestsVarargs.LV`, block 0 of `mF` is the variadic definition
`int f(int n, ...)` and nothing else. -/
theorem lv_callee {b : BlockId} {blk : Block} {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    {s : PtrSub} (hn : SemTestsVarargs.mF.norm (.blk 0 0 .whole) = .blk b 0 s) (hb : SemTestsVarargs.mF.blocks b = some blk)
    (hk : blk.kind = .function (some u) sym) (hd : SemTestsVarargs.LV.funDefIn u sym = some (d, body)) :
    d = SemTestsVarargs.fdV ∧ body = SemTestsVarargs.bodyV := by
  simp only [Mem.norm, C.Ptr.blk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  simp only [SemTestsVarargs.mF, ite_true, Option.some.injEq] at hb
  subst hb
  simp only [SemTestsVarargs.fBlk, BlockKind.function.injEq, Option.some.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  have e : SemTestsVarargs.LV.funDefIn 0 "f" = some (SemTestsVarargs.fdV, SemTestsVarargs.bodyV) := rfl
  rw [e] at hd
  cases hd
  exact ⟨rfl, rfl⟩

/-- `f(1, missing())` for the variadic `int f(int n, ...)` of
`SemTestsVarargs.LV`, with `missing` returning a `struct pt` and falling
off its end: the missing value, a variadic argument, has no layout
(`vaLayout`), so no call step is made, and the call is undefined (C17
6.9.1p12, `Step.callUB`). It is neither a variadic call outside the
domain (`VaCallOut`) nor one left out for a structure argument's layout
(`CallReady`): both ask that no argument be a missing value. -/
theorem call_missing_variadic_ub (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step SemTestsVarargs.LV E log
      (.expr (.op (SemTestsVarargs.callF missingE) intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val .void []]) c k a stk SemTestsVarargs.mF) none .wrong := by
  have hvals : ∀ {p vs fps}, valsOf [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val .void []] =
      some (.ptr p :: vs, fps) → p = .blk 0 0 .whole ∧ vs = [.int 1, .void] := fun h => by
    simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at h
    exact ⟨h.1.1.symm, h.1.2.symm⟩
  refine .callUB (Plug.here (r' := .hole [])) ?_ ?_ ⟨.inr ?_, ?_⟩ (by simp [RExpr.done]) ?_ rfl
  · rintro ⟨_, _, _, _, _, _, hv, -, -, -, -, hp, -⟩
    obtain ⟨-, rfl⟩ := hvals hv
    exact (hp .void (by simp)).2 rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, hv, -, -, -, -, hp, -⟩
    obtain ⟨-, rfl⟩ := hvals hv
    exact (hp .void (by simp)).2 rfl
  · rintro ⟨_, _, _, _, _, _, hv, -, -, -, -, hp, -⟩
    obtain ⟨-, rfl⟩ := hvals hv
    exact (hp .void (by simp)).1 rfl
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, hv, -, -, -, -, hp, -⟩
    obtain ⟨-, rfl⟩ := hvals hv
    exact (hp .void (by simp)).1 rfl
  · rintro ⟨l, s, h⟩
    cases h with
    | internal hp hv _ hn hb _ hk hd hnv | internalVol hp hv _ hn hb _ hk hd hnv
    | internalMem hp hv _ hn hb _ hk hd hnv | internalMemVol hp hv _ hn hb _ hk hd hnv =>
      cases hp with
      | here =>
        obtain ⟨rfl, -⟩ := hvals hv
        obtain ⟨rfl, -⟩ := lv_callee hn hb hk hd
        cases hnv
      | kid hi hp' =>
        rename_i i _ _
        rcases i with _ | _ | _ | i <;> simp at hi <;> subst hi <;> cases hp'
    | internalVa hp hv _ hn hb _ hk hd _ _ _ _ _ _ _ hl =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := hvals hv
        obtain ⟨rfl, rfl⟩ := lv_callee hn hb hk hd
        have hs : ∀ m, snapLens a m (.composite 0) = .composite 0 := fun _ => rfl
        simp [vaArgsOf, vaLayout, vaClass, vaWords, missingE, SemTestsVarargs.bodyV, Ast.Expr.ty, ptTy, QualType.ty, hs] at hl
      | kid hi hp' =>
        rename_i i _ _
        rcases i with _ | _ | _ | i <;> simp at hi <;> subst hi <;> cases hp'
    | external hp hv _ hn hb _ hk | placeRefused hp hv _ hn hb _ hk | externalMem hp hv _ hn hb _ hk
    | placeMemRefused hp hv _ hn hb _ hk =>
      cases hp with
      | here =>
        obtain ⟨rfl, -⟩ := hvals hv
        simp only [Mem.norm, C.Ptr.blk.injEq] at hn
        obtain ⟨rfl, -⟩ := hn
        simp only [SemTestsVarargs.mF, ite_true, Option.some.injEq] at hb
        subst hb
        cases hk
      | kid hi hp' =>
        rename_i i _ _
        rcases i with _ | _ | _ | i <;> simp at hi <;> subst hi <;> cases hp'

/-- The body of `h` between the call (`call_agg_internal`: `p` is block
1, holding the argument's bytes) and the return (`ret_agg_internal`):
`return p;` evaluates `p` (`Step.retSome`, `Red.unfold`,
`Red.localVar`), reads its 16 bytes whole (`Red.loadAgg`) and returns
them (`Step.retV`), so `h(t)` is `t`'s bytes. -/
theorem echo_body (E : EnvSpec) (log : List Event) (F : Frame) (stk : List Frame) (a' : Act) (m' m'' : Mem)
    (hu : a'.unit = 0) (hl : a'.locals "p" = some 1) {bs : List AByte} (hld : m'.LoadAgg 16 8 (.blk 1 0 .whole) 1 0 m'' bs) :
    let k := Cont.endBlock [1] .stop
    Step Lh E log (.stmt hBody.body k a' (F :: stk) m') none (.expr (.src pRead) .ret k a' (F :: stk) m') ∧
    Step Lh E log (.expr (.src pRead) .ret k a' (F :: stk) m') none
      (.expr (.op (.conv .lvalue pLv false false []) ptTy [.src pLv]) .ret k a' (F :: stk) m') ∧
    Step Lh E log (.expr (.op (.conv .lvalue pLv false false []) ptTy [.src pLv]) .ret k a' (F :: stk) m') none
      (.expr (.op (.conv .lvalue pLv false false []) ptTy [.loc (.blk 1 0 .whole) []]) .ret k a' (F :: stk) m') ∧
    Step Lh E log (.expr (.op (.conv .lvalue pLv false false []) ptTy [.loc (.blk 1 0 .whole) []]) .ret k a' (F :: stk) m') none
      (.expr (.val (.agg bs) ([] ++ aggBits 1 0 16 ++ aggTouches false 1 0 16)) .ret k a' (F :: stk) m'') ∧
    Step Lh E log (.expr (.val (.agg bs) ([] ++ aggBits 1 0 16 ++ aggTouches false 1 0 16)) .ret k a' (F :: stk) m'') none
      (.ret (.agg bs) k a' (F :: stk) m'') := by
  have hc : Lh.comps a'.unit = cs2 := by rw [hu]; rfl
  have hsrc : ∀ (x : Ast.Expr) n' ty' kids' r' e', ¬ Plug (.src x) (.op n' ty' kids') r' e' :=
    fun _ _ _ _ _ _ h => by cases h
  refine ⟨.retSome, .exprStep (fun ⟨_, _, _, _, _, hp, _⟩ => hsrc _ _ _ _ _ _ hp) (.of_plug (by rfl) .here)
    (show Red _ (.src (.mk (.conv .lvalue pLv false false []) ptTy .rvalue default)) _ _ _ from .unfold (es := [pLv]) rfl),
    .exprStep (noExprConflict_one _ _ _ (hsrc _)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.localVar hl), ?_,
    .retV (fun h => nomatch h)⟩
  refine .exprStep (noExprConflict_one _ _ _ fun _ _ _ _ _ h => by cases h) (.of_plug (by rfl) .here) (.loadAgg (c := 0) rfl ?_ rfl ?_ ?_ hld
    (fun _ _ ⟨_, hx, _⟩ => by cases hx))
  · show ¬ VolIn (Lh.comps a'.unit) ptTy
    rw [hc]; exact pt_novol
  · show objSize T (Lh.comps a'.unit) (Lh.enums a'.unit) ptTy.ty = some 16
    rw [hc]; rfl
  · show objAlign T (Lh.comps a'.unit) (Lh.enums a'.unit) ptTy.ty = some 8
    rw [hc]; rfl

/-- And the caller's `h(t).x` reads `x` (offset 4) from those bytes
(`Red.memberVal`). -/
theorem echo_member_x (a : Act) (hu : a.unit = 0) (m : Mem) :
    Red ⟨Lh, a⟩ (.op (.member (.mk (.call (.mk (.var (.global "h")) (.mk (.pointer (.mk (.function hTy) {} none)) {} none)
        .rvalue default) #[.mk (.var (.local "t")) ptTy .rvalue default] hTy false) ptTy .rvalue default) 0 1) intTy
        [.val (.agg ones) []]) m
      (.val (.int 0x01010101) []) m := by
  have hm : memberOf (Lh.comps a.unit) 0 1 = some { name := some "x", type := intTy, offset := 4, align := 4 } := by
    rw [hu]; rfl
  have hb : (List.drop 4 ones).take (Chunk.int 4 true).size = [.int 1, .int 1, .int 1, .int 1] := by decide
  have hv : (Val.int 0x01010101) = .int (intOfBytes true [1, 1, 1, 1]) := by decide
  refine .memberVal (ch := .int 4 true) (al := 4) hm rfl rfl (by show 4 + 4 ≤ 16; decide) ?_
  rw [show ({ name := some "x", type := intTy, offset := 4, align := 4 } : Member).offset = 4 from rfl, hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
    (.other (fun _ _ h => nomatch h) .nil)))) rfl

/-- The bytes of `struct pt t = { 1, 2, 3 };`: `Step.initAgg` zeroes the
object first, padding included, then the stores write `c`, `x` and `y`
(`init_agg_value`, `init_whole_no_zero` for the steps). -/
def t123 : List AByte := ([1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int

theorem t123_def : ∀ b ∈ t123, ∃ v, b = .int v := by
  intro b hb; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact ⟨v, rfl⟩

/-- A whole read of the 16 bytes at the start of block 1, given them. -/
theorem loadAgg_blk1 {m : Mem} {blk : Block} {bs : List AByte} (hb : m.blocks 1 = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) (hs : 0 + 16 ≤ blk.size) (hal : 8 ∣ blk.align) (hbs : Mem.getBytes blk 0 16 = bs) :
    m.LoadAgg 16 8 (.blk 1 0 .whole) 1 0 (m.commit (.blk 1 0 .whole) true) bs :=
  hbs ▸ .mk (.blk hb ha ho hs (aligned_of _ _ _ 0 8 hb hal (Nat.dvd_zero 8))) hb

/-- `h(t)` with `t` holding `t123` enters `h` (`CallStep.internal`,
`BindParams.consAgg`): `p` is block 1, which a whole read of `p` reads as
`t123` (`Mem.LoadAgg`). -/
theorem call_agg_t123 (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' m'', Step Lh E log (.expr (.op hCall ptTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.agg t123) []]) c k X.act stk hMem)
        none (.stmt hBody.body (.endBlock [1] .stop) a' (.internal (.hole []) c k X.act :: stk) m') ∧
      a'.unit = 0 ∧ retInMem Lh.target (Lh.comps a'.unit) (Lh.enums a'.unit) a'.fn.type.ret.ty = false ∧
      a'.locals "p" = some 1 ∧ m'.LoadAgg 16 8 (.blk 1 0 .whole) 1 0 m'' t123 := by
  have hs : VerifiedCC.C.SemTestsR1.Small hMem := by
    refine ⟨fun b blk hb => ?_, rfl⟩
    simp only [hMem] at hb
    split at hb
    · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
    · cases hb
  have h₁ := VerifiedCC.C.SemTestsR1.small_alloc hMem 16 8 (Lh.declTy 0 ptTy) hs (by decide) (by decide) (by decide)
  refine ⟨_, _, _, .call (VerifiedCC.C.SemTestsR1.noExprConflict_vals _ _ _ (by simp))
    (.internal (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "h") .here rfl
      (VerifiedCC.C.SemTestsR1.noConflict_empty [[], []] (by simp)) rfl rfl rfl rfl rfl rfl
      (lh_compat (by decide)) (.cons (.inl (lh_compat (by decide))) .nil) (by simp [Passable, Val.Indet]) rfl rfl
      (.consAgg (c := 0) (n := 16) rfl pt_novol rfl (by decide) ⟨_, VerifiedCC.C.SemTestsR1.small_consistent _ h₁⟩
        (padStore_refl (laidOut_flat rfl rfl) t123_def)
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (by decide) (Nat.dvd_zero 8))) rfl rfl) .nil)) rfl,
    rfl, rfl, rfl, loadAgg_blk1 rfl rfl rfl (by decide) (by decide) (by decide)⟩

/-- With distinct members, `h(t).x` reads `x`'s own bytes, 2, neither
`c`'s nor `y`'s (`Red.memberVal` at the member's offset; the shapes are
the frontend's, `SemTestsStructAbiFrontend.frontend_echo`). -/
theorem echo_member_distinct (a : Act) (hu : a.unit = 0) (m : Mem) :
    Red ⟨Lh, a⟩ (.op (.member (.mk hCall ptTy .rvalue default) 0 1) intTy [.val (.agg t123) []]) m
      (.val (.int 2) []) m := by
  have hm : memberOf (Lh.comps a.unit) 0 1 = some { name := some "x", type := intTy, offset := 4, align := 4 } := by
    rw [hu]; rfl
  have hb : (List.drop 4 t123).take (Chunk.int 4 true).size = [.int 2, .int 0, .int 0, .int 0] := by decide
  have hv : (Val.int 2) = .int (intOfBytes true [2, 0, 0, 0]) := by decide
  refine .memberVal (ch := .int 4 true) (al := 4) hm rfl rfl (by show 4 + 4 ≤ 16; decide) ?_
  rw [show ({ name := some "x", type := intTy, offset := 4, align := 4 } : Member).offset = 4 from rfl, hb, hv]
  exact .int (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
    (.other (fun _ _ h => nomatch h) .nil)))) rfl

/-- **`h(t).x` for `struct pt t = { 1, 2, 3 };`, connected**: the call
binds `t`'s bytes to `p` (`call_agg_t123`), `return p;` reads them whole
and returns them (`echo_body`, `ret_agg_internal`), and the member read
from the returned value is 2 (`echo_member_distinct`): binding, return
and member selection compose, each state the next step's. -/
theorem echo_round_trip (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' m'',
      let kb := Cont.endBlock [1] .stop
      let F := Frame.internal (.hole []) c k X.act
      Step Lh E log (.expr (.op hCall ptTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.agg t123) []]) c k X.act stk hMem)
        none (.stmt hBody.body kb a' (F :: stk) m') ∧
      Step Lh E log (.stmt hBody.body kb a' (F :: stk) m') none (.expr (.src pRead) .ret kb a' (F :: stk) m') ∧
      Step Lh E log (.expr (.src pRead) .ret kb a' (F :: stk) m') none
        (.expr (.op (.conv .lvalue pLv false false []) ptTy [.src pLv]) .ret kb a' (F :: stk) m') ∧
      Step Lh E log (.expr (.op (.conv .lvalue pLv false false []) ptTy [.src pLv]) .ret kb a' (F :: stk) m') none
        (.expr (.op (.conv .lvalue pLv false false []) ptTy [.loc (.blk 1 0 .whole) []]) .ret kb a' (F :: stk) m') ∧
      Step Lh E log (.expr (.op (.conv .lvalue pLv false false []) ptTy [.loc (.blk 1 0 .whole) []]) .ret kb a' (F :: stk) m')
        none (.expr (.val (.agg t123) ([] ++ aggBits 1 0 16 ++ aggTouches false 1 0 16)) .ret kb a' (F :: stk) m'') ∧
      Step Lh E log (.expr (.val (.agg t123) ([] ++ aggBits 1 0 16 ++ aggTouches false 1 0 16)) .ret kb a' (F :: stk) m'')
        none (.ret (.agg t123) kb a' (F :: stk) m'') ∧
      Step Lh E log (.ret (.agg t123) kb a' (F :: stk) m'') none
        (.expr (.val (.agg t123) []) c k X.act stk (m''.freeAll kb.scopes)) ∧
      Red ⟨Lh, X.act⟩ (.op (.member (.mk hCall ptTy .rvalue default) 0 1) intTy [.val (.agg t123) []])
        (m''.freeAll kb.scopes) (.val (.int 2) []) (m''.freeAll kb.scopes) := by
  obtain ⟨a', m', m'', hc, hu, hd, hl, hld⟩ := call_agg_t123 E log c k stk
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := echo_body E log (.internal (.hole []) c k X.act) stk a' m' m'' hu hl hld
  exact ⟨a', m', m'', hc, h₁, h₂, h₃, h₄, h₅, ret_agg_internal E log c k stk a' m'' hd t123,
    echo_member_distinct X.act rfl _⟩

end VerifiedCC.C.SemTestsStructAbi
