/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsEnumConv
import VerifiedCC.C.SemTestsIndet
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsVolRMW
import VerifiedCC.C.WritableTactics

/-!
# Accesses of the enumerated types (docs/design/ENUMS.md, E2a)

A complete enumerated type whose compatible integer type is wider than a
byte and not bit-precise (`IntKind.bits`) has that type's chunk (`chunkOf`, C17 6.7.2.2p4: GCC gives it that type's
representation), so its objects are loaded and stored as that type's,
volatile ones with that type's events (`VolAbi.enum`), and `++`/`--` and
the integer compound assignments read its kind through `intKindIn`.
Each positive test below fails on the rules before E2a; the negative ones
(`*_none`, `*_not_inSlice`, `*_no_step`, `*_not_`) pin refusals that
continue. Before E2a an enumerated type
had no chunk (so no access, `accessOf`), `VolAbi` no enumerated case,
and `Red.incDec` and the compound domain asked `.int`.

The unit is `SemTestsEnumConv.unitE`: `enum U` (entry 0, compatible with
`unsigned int`), `S` (1, `int`), packed `P` (2, `unsigned char`), the
incomplete `F` (3), C23 `enum B : bool` (4), `W : __int128` (5) and
packed `C` (6, `signed char`).

* the access: `access_enum`, `access_senum`, `access_wenum`, and since
  E5a the one-byte ones, `access_penum`, `access_cenum`; still none for
  the `bool`-backed one and an incomplete one: `access_benum_none`,
  `access_fenum_none`, `access_bits_enum_none`;
* loads and stores (6.3.2.1p2, 6.5.16.1p2): `enum_load_steps`,
  `enum_store_steps`, `senum_load_negative`;
* a member of a structure value: `enum_member_val_steps`;
* an indeterminate enumerated object (#574, `Mem.LoadV.wide`):
  `enum_read_picks`;
* one-byte enumerations (E5a): `penum_access_uchar`, `cenum_access_schar`,
  `penum_not_char`, `penum_load_ff`, `cenum_load_ff` (one byte decoded
  both ways), `penum_read_picks`, `cenum_read_picks`, `pick_ff_both`,
  `penum_reread`;
* `++`/`--` (6.5.2.4, 6.5.3.1): `enum_inc_steps`, `enum_incDec_inSlice`,
  `incomplete_incDec_not_inSlice`; compound assignment's domain:
  `enum_compound_inSlice`, `enum_compound_steps`; `v += p` stays refused: `enum_intPtrAdd_not_inSlice`,
  `enum_intPtrAdd_no_step`;
* volatile accesses (5.1.2.3p6, 6.7.3p8): `vol_enum_read_event`,
  `vol_enum_store_event`, `vol_enum_rmw_redex`, `vol_senum_add_events`, `vol_enum_abi`,
  `vol_wenum_abi`, `vol_shenum_abi`.
-/

namespace VerifiedCC.C.SemTestsEnumAccess

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsEnumConv (unitE LE)
open VerifiedCC.C.SemTestsVolatile (mem blk seven zeros resolve4 reveal16 exposeInts lv rv)

abbrev T : Target := Target.x86_64_linux

/-- The activation of unit 0, whose enum table is `unitE.enums`. -/
def act0 : Act := Act.start 0 default default
def ctx : Ctx := ⟨LE, act0⟩

theorem enums0 : LE.enums act0.unit = unitE.enums := rfl

def qe (e : Nat) (q : Quals := {}) : QualType := .mk (.enum e) q none
/-- `enum U`, compatible with `unsigned int`. -/
def eTy : QualType := qe 0
def veTy : QualType := qe 0 { volatile := true }
def uintTy : QualType := .mk (.int .uint) {} none

/-! ### The access -/

theorem access_enum : accessOf T unitE.enums eTy = some (.int 4 false, 4) := rfl
theorem access_senum : accessOf T unitE.enums (qe 1) = some (.int 4 true, 4) := rfl
theorem access_wenum : accessOf T unitE.enums (qe 5) = some (.int 16 true, 16) := rfl

/-- A one-byte enum (E5a) is accessed as its compatible character type:
packed `P` as `unsigned char`, packed `C` as `signed char`. -/
theorem access_penum : accessOf T unitE.enums (qe 2) = some (.int 1 false, 1) := rfl
theorem access_cenum : accessOf T unitE.enums (qe 6) = some (.int 1 true, 1) := rfl
/-- C23 `enum B : bool`, outside C17, has none. -/
theorem access_benum_none : accessOf T unitE.enums (qe 4) = none := rfl
/-- An incomplete enum has none: its compatible type is not known. -/
theorem access_fenum_none : accessOf T unitE.enums (qe 3) = none := rfl

/-- An entry whose compatible type is one of the frontend's bit-precise
kinds has none either, as that kind has no chunk as an integer type:
`.bits false 40`, which the frontend records for GCC's
`enum E : __typeof__(s.b + 0)` with `s.b` an `unsigned long b : 40`
bit-field (its `tests/json/bits_enum.c`). -/
theorem access_bits_enum_none :
    accessOf T #[{ SemTestsEnumConv.eU with compatible := .bits false 40 }] (qe 0) = none := rfl

/-! ### Loads and stores

Block 0 is `SemTestsVolatile.mem 8 seven`'s, with the declared type
`enum U[2]` (not volatile); the access is at offset 4, which holds 7. -/

def eArr : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := unitE.enums, type := SemTests.fxArr eTy 2 }

def eload : RExpr := .op (.conv .lvalue (lv eTy) false false []) eTy [.loc (.blk 0 4 .whole) []]

theorem decodeU7 {ty : DeclTy} : Mem.Decode ((mem 8 seven ty).commit (.blk 0 4 .whole) true) (.int 4 false)
    (Mem.getBytes (blk 8 seven ty) 4 4) (mem 8 seven ty) (.int 7) := by
  rw [SemTestsVolatile.seven_bytes]; exact .int (exposeInts _ [7, 0, 0, 0]) rfl

/-- **An enumerated object is loaded as its compatible type** (6.3.2.1p2,
6.7.2.2p4): `v` holding 7 reads 7. Before E2a `accessOf` gave none, so no
rule had this step. -/
theorem enum_load_steps : ∃ fp, Red ctx eload (mem 8 seven eArr) (.val (.int 7) fp) (mem 8 seven eArr) :=
  ⟨_, .load (c := .int 4 false) (al := 4) (b := 0) (off := 4) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeU7) (by simp)) (by simp [WriteClash])⟩

def sload : RExpr := .op (.conv .lvalue (lv (qe 1)) false false []) (qe 1) [.loc (.blk 0 4 .whole) []]

def negBytes : Nat → AByte := fun i => if 4 ≤ i ∧ i < 8 then .int 0xff else .int 0

theorem decodeNeg : Mem.Decode ((mem 8 negBytes eArr).commit (.blk 0 4 .whole) true) (.int 4 true)
    (Mem.getBytes (blk 8 negBytes eArr) 4 4) (mem 8 negBytes eArr) (.int (-1)) := by
  rw [show Mem.getBytes (blk 8 negBytes eArr) 4 4 = ([0xff, 0xff, 0xff, 0xff] : List (BitVec 8)).map .int from rfl]
  exact .int (exposeInts _ [0xff, 0xff, 0xff, 0xff]) rfl

/-- **A signed-compatible enum reads with its type's signedness**: `enum
S` (compatible with `int`) holding `0xffffffff` reads −1. -/
theorem senum_load_negative :
    ∃ fp, Red ctx sload (mem 8 negBytes eArr) (.val (.int (-1)) fp) (mem 8 negBytes eArr) :=
  ⟨_, .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeNeg) (by simp)) (by simp [WriteClash])⟩

def estore : RExpr := .op (.assign (lv eTy) (rv eTy)) eTy [.loc (.blk 0 4 .whole) [], .val (.int 1) []]

theorem noConflict_nil : NoConflict [[], []] := by
  intro i j f g _ hi _ hc
  obtain ⟨x, hx, -⟩ := hc
  have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
  subst this; cases hx

theorem noConflict_nil_right (f : Footprint) : NoConflict [f, []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- A compound assignment whose right operand touched nothing passes its
conflict check. -/
theorem compoundNC_nil_right (f : Footprint) (t : Touch) : CompoundNoConflict f t [] :=
  ⟨noConflict_nil_right f, by rintro ⟨x, -, y, hy, -⟩; simp at hy⟩

/-- **A store to an enumerated object is its compatible type's**
(6.5.16.1p2): 1 is written as four bytes at offset 4, the bytes before
kept. -/
theorem enum_store_steps : ∃ m' fp, Red ctx estore (mem 8 seven eArr) (.val (.int 1) fp) m' ∧
    ∃ blk', m'.blocks 0 = some blk' ∧ (List.range 8).map blk'.contents =
      [.int 0, .int 0, .int 0, .int 0, .int 1, .int 0, .int 0, .int 0] :=
  ⟨_, _, .assign (c := .int 4 false) (al := 4) (b := 0) (off := 4) rfl rfl noConflict_nil
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by simp [WriteClash]),
    Mem.setBytes (blk 8 seven eArr) 4 ((bytesOfInt 4 1).map .int), by simp [Mem.update, Mem.commit, mem], by decide⟩

/-! ### An indeterminate enumerated object (#574)

`SemTestsIndet.uMem`'s block 0 is a never-written four-byte object, not
`register`-like. Read through `enum U`, its bytes are picked as an
`unsigned int`'s are (`Mem.LoadV.wide`; ENUMS.md ruling 4's witness). -/

def iload : RExpr := .op (.conv .lvalue (lv eTy) false false []) eTy [.loc (.blk 0 0 .whole) []]

/-- **A never-written enumerated object reads as a picked value**, as its
compatible type does: an unspecified value, not undefined (6.2.6.1p5,
no trap representation). -/
theorem enum_read_picks (a b c d : BitVec 8) :
    ∃ fp, Red ctx iload SemTestsIndet.uMem (.val (.int (intOfBytes false [a, b, c, d])) fp)
      (SemTestsIndet.pick4Mem [a, b, c, d]) := by
  refine ⟨_, .load (c := .int 4 false) (al := 4) (b := 0) (off := 0) rfl rfl ?_ (by simp [WriteClash])⟩
  exact .wide (xs := [a, b, c, d]) rfl
    (.mk (.blk rfl rfl rfl (by decide) (fun _ hc => by simpa [Mem.locOf, Ptr.loc, Mem.setBytes, SemTestsIndet.uBlk, SemTests.blk0] using (hc.1.1 0 _ rfl).1)) rfl
      (.indet (by simp) (by simp)
        (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
          (.other (fun _ _ h => by cases h) .nil))))
        (by simp [Mem.intBytes, Mem.intByte, Mem.getBytes, SemTestsIndet.uBlk, SemTests.blk0, Chunk.size,
          show List.range 4 = [0, 1, 2, 3] from rfl])))
    rfl (.mk rfl rfl rfl ⟨0, by simp, rfl⟩)
    (.mk (.blk rfl rfl rfl (by simp [Mem.setBytes, SemTestsIndet.uBlk, SemTests.blk0, Chunk.size])
        (fun _ hc => by simpa [Mem.locOf, Ptr.loc, Mem.setBytes, SemTestsIndet.uBlk, SemTests.blk0] using (hc.1.1 0 _ rfl).1)) rfl
      (by show Mem.Decode _ _ (Mem.getBytes (Mem.setBytes SemTestsIndet.uBlk 0
              (Mem.fillUndef (Mem.getBytes SemTestsIndet.uBlk 0 4) [a, b, c, d])) 0 4) _ _
          rw [SemTestsIndet.pick4_bytes]
          exact .int (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
            (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))) rfl))

/-! ### One-byte enumerations (E5a)

The packed `P` (entry 2, `unsigned char`) and `C` (entry 6, `signed
char`) are accessed as their compatible character types are, so every
rule of a character read applies to them as it does to those types
(`LoadChar`: the pick of an indeterminate byte, kept once chosen, and a
foreign read leaving the byte `.undef`, `SemTestsIndet`), while their
types are not character types. -/

def ucQ : QualType := .mk (.int .uchar) {} none
def scQ : QualType := .mk (.int .schar) {} none

/-- **A one-byte enumeration has its compatible character type's access**,
chunk and alignment alike. -/
theorem penum_access_uchar : accessOf T unitE.enums (qe 2) = accessOf T unitE.enums ucQ := rfl
theorem cenum_access_schar : accessOf T unitE.enums (qe 6) = accessOf T unitE.enums scQ := rfl

/-- **...but is no character type** where a rule names those (7.16.1.1p2's
character-pointer exception, `isCharPtr`). -/
theorem penum_not_char : isCharPtr (.pointer (qe 2)) = false ∧ isCharPtr (.pointer (qe 6)) = false := ⟨rfl, rfl⟩

def ffAt4 : Nat → AByte := fun i => if i = 4 then .int 0xff else .int 0

def bload (e : Nat) : RExpr := .op (.conv .lvalue (lv (qe e)) false false []) (qe e) [.loc (.blk 0 4 .whole) []]

theorem resolve1 : (mem 8 ffAt4 eArr).Resolve (.blk 0 4 .whole) 1 1 0 4 :=
  .blk rfl rfl rfl (by simp [blk]) (fun _ _ => Nat.mod_one _)

theorem decodeFF (s : Bool) : Mem.Decode ((mem 8 ffAt4 eArr).commit (.blk 0 4 .whole) true) (.int 1 s)
    (Mem.getBytes (blk 8 ffAt4 eArr) 4 1) (mem 8 ffAt4 eArr) (.int (intOfBytes s [0xff])) := by
  rw [show Mem.getBytes (blk 8 ffAt4 eArr) 4 1 = ([0xff] : List (BitVec 8)).map .int from rfl]
  exact .int (exposeInts _ [0xff]) rfl

/-- **One byte decoded both ways** (6.2.6.2p1, p2: GCC gives each its
compatible type's representation): the byte `0xff` reads 255 through
the `unsigned char`-compatible `enum P` and -1 through the `signed
char`-compatible `enum C`. -/
theorem penum_load_ff : ∃ fp, Red ctx (bload 2) (mem 8 ffAt4 eArr) (.val (.int 255) fp) (mem 8 ffAt4 eArr) :=
  ⟨_, .load (c := .int 1 false) (al := 1) (b := 0) (off := 4) rfl rfl
    (.ofLoad (.mk resolve1 rfl (decodeFF false)) (by simp)) (by simp [WriteClash])⟩
theorem cenum_load_ff : ∃ fp, Red ctx (bload 6) (mem 8 ffAt4 eArr) (.val (.int (-1)) fp) (mem 8 ffAt4 eArr) :=
  ⟨_, .load (c := .int 1 true) (al := 1) (b := 0) (off := 4) rfl rfl
    (.ofLoad (.mk resolve1 rfl (decodeFF true)) (by simp)) (by simp [WriteClash])⟩

def pload0 (e : Nat) : RExpr := .op (.conv .lvalue (lv (qe e)) false false []) (qe e) [.loc (.blk 0 0 .whole) []]

/-- **A never-written byte read through a one-byte enumerated lvalue is a
picked value** (block 0 of `SemTestsIndet.uMem`, declared `int`: the
model checks no effective type, C17 6.5p6, p7; `LoadChar.pick`, as
`unsigned char` and `signed char` do,
`c17-145`): an unspecified value, not undefined (6.2.6.1p5: no trap
representation), the byte written back, so `0xff` picked is 255 through
`enum P` and -1 through `enum C`. -/
theorem penum_read_picks (x : BitVec 8) :
    ∃ fp, Red ctx (pload0 2) SemTestsIndet.uMem (.val (.int (intOfBytes false [x])) fp) (SemTestsIndet.pickMem x) :=
  ⟨_, .load (c := .int 1 false) (al := 1) (b := 0) (off := 0) rfl rfl (SemTestsIndet.pick_read false x)
    (by simp [WriteClash])⟩
theorem cenum_read_picks (x : BitVec 8) :
    ∃ fp, Red ctx (pload0 6) SemTestsIndet.uMem (.val (.int (intOfBytes true [x])) fp) (SemTestsIndet.pickMem x) :=
  ⟨_, .load (c := .int 1 true) (al := 1) (b := 0) (off := 0) rfl rfl (SemTestsIndet.pick_read true x)
    (by simp [WriteClash])⟩
theorem pick_ff_both : intOfBytes false [0xff] = 255 ∧ intOfBytes true [0xff] = -1 := by decide

/-- **A repeated read agrees** (`c17-145`): after the first read through
`enum P` of the never-written byte picked `x` (`penum_read_picks`, into
`pickMem x`), a second `enum P` read steps from that memory and reads `x`
again, changing nothing; and any read at `enum P`'s access there does
(`SemTestsIndet.pick_stable`). -/
theorem penum_reread (x : BitVec 8) :
    (∃ fp, Red ctx (pload0 2) (SemTestsIndet.pickMem x) (.val (.int (intOfBytes false [x])) fp)
      (SemTestsIndet.pickMem x)) ∧
    accessOf T unitE.enums (qe 2) = some (.int 1 false, 1) ∧
    ∀ {b off m'' v}, (SemTestsIndet.pickMem x).LoadV (.int 1 false) 1 (.blk 0 0 .whole) b off m'' v →
      v = .int (intOfBytes false [x]) ∧ m'' = SemTestsIndet.pickMem x := by
  refine ⟨?_, rfl, fun h => SemTestsIndet.pick_stable h⟩
  obtain ⟨m'', v, hl⟩ : ∃ m'' v, (SemTestsIndet.pickMem x).LoadV (.int 1 false) 1 (.blk 0 0 .whole) 0 0 m'' v :=
    ⟨_, _, .char (.load (.mk (.blk rfl rfl rfl (by simp [Mem.setBytes, SemTestsIndet.uBlk, SemTests.blk0, Chunk.size]) (fun _ _ => Nat.mod_one _)) rfl
      (.int (.other (fun _ _ h => by cases h) .nil) rfl)) (by simp))⟩
  obtain ⟨rfl, rfl⟩ := SemTestsIndet.pick_stable hl
  exact ⟨_, .load (c := .int 1 false) (al := 1) (b := 0) (off := 0) rfl rfl hl (by simp [WriteClash])⟩

/-! ### A member of a structure value

`f().e` for `struct e { enum E e; char c; }` (composite 0 here, its
member `e` of `enum U`, compatible with `unsigned int`). -/

def eComp : Composite :=
  { tag := some "e", isUnion := false,
    members := #[{ name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 4, align := 1 }],
    size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def unitM : Program := { unitE with composites := #[eComp] }
def LM : Linked := { target := T, profile := fun _ => .base, units := [unitM] }
def ctxM : Ctx := ⟨LM, act0⟩
def eCall : Ast.Expr := .mk (.var (.local "f")) (.mk (.composite 0) {} none) .rvalue default

def eBytes : List AByte := ([7, 0, 0, 0, 9, 0, 0, 0] : List (BitVec 8)).map .int

/-- **An enumerated member of a structure value is read as its
compatible type** (6.5.2.3p3, `Red.memberVal`): `f().e` of the bytes
`7 0 0 0 9 ...` is 7. Before E2a the member had no access, so no step. -/
theorem enum_member_val_steps (m : Mem) :
    Red ctxM (.op (.member eCall 0 0) (qe 0) [.val (.agg eBytes) []]) m (.val (.int 7) []) m := by
  refine .memberVal (mb := { name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 })
    (ch := .int 4 false) (al := 4) rfl rfl rfl (by decide) ?_
  exact .int (exposeInts _ [7, 0, 0, 0]) rfl

/-! ### `++`, `--` and compound assignment -/

/-- **`++` and `--` of an enumerated lvalue are in the domain**, at its
compatible kind (`intKindIn`); before E2a the domain asked `.int`. -/
theorem enum_incDec_inSlice :
    NodeInSlice T unitE.enums (.incDec false true (lv eTy) (.unsigned 32) uintTy false) eTy :=
  ⟨rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩

/-- An incomplete enumerated lvalue is not: it has no access. -/
theorem incomplete_incDec_not_inSlice :
    ¬ NodeInSlice T unitE.enums (.incDec false true (lv (qe 3)) (.unsigned 32) uintTy false) (qe 3) := by
  rintro ⟨-, h, -⟩; cases h

/-- **So is a compound assignment to one** with an integer computation
type. -/
theorem enum_compound_inSlice :
    NodeInSlice T unitE.enums (.compoundAssign .add (.unsigned 32) (lv eTy) (rv uintTy) uintTy .assign .assign false) eTy :=
  ⟨rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩

/-- `int *p`, the pointer operand of `v += p`. -/
def pE : Ast.Expr := .mk (.var (.local "p")) (.mk (.pointer (.mk (.int .int) {} none)) {} none) .rvalue default

/-- **`v += p` on an enumerated `v` stays outside the domain**: GNU's
`i += p` is for an integer `i` only, and GCC rejects `e += p` for an
enumerated `e` (even with `-fpermissive`; C17 6.5.16.2p1 allows neither). -/
theorem enum_intPtrAdd_not_inSlice :
    ¬ NodeInSlice T unitE.enums (.intPtrAddAssign (lv eTy) pE 4 .pointerToInt) eTy := by
  rintro ⟨-, -, ⟨_, h⟩, -⟩; cases h

/-- ... and has no step (`Red.intPtrAdd` asks an integer lvalue). -/
theorem enum_intPtrAdd_no_step (q : Ptr) (r : RExpr) (m m' : Mem) :
    ¬ Red ctx (.op (.intPtrAddAssign (lv eTy) pE 4 .pointerToInt) eTy [.loc (.blk 0 4 .whole) [], .val (.ptr q) []]) m r m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | intPtrAdd _ _ _ _ _ _ _ _ _ hk => obtain ⟨_, hk⟩ := hk; cases hk

def ecomp : RExpr :=
  .op (.compoundAssign .add (.unsigned 32) (lv eTy) (rv uintTy) uintTy .intPromotion .assign false) eTy
    [.loc (.blk 0 4 .whole) [], .val (.int 1) []]

/-- **`v += 1` on an enumerated `v` holding 7** reads 7 as `unsigned
int`, adds in `unsigned int` and stores 8 back at the compatible type
(`Red.compound`, 6.5.16.2p3), the bytes before `v` kept. -/
theorem enum_compound_steps : ∃ m' fp, Red ctx ecomp (mem 8 seven eArr) (.val (.int 8) fp) m' ∧
    ∃ blk', m'.blocks 0 = some blk' ∧ (List.range 8).map blk'.contents =
      [.int 0, .int 0, .int 0, .int 0, .int 8, .int 0, .int 0, .int 0] :=
  ⟨_, _, .compound (c := .int 4 false) (al := 4) (b := 0) (off := 4) (s := false) (w := 32)
      (m₁ := mem 8 seven eArr) (m₂ := mem 8 seven eArr) (m₃ := mem 8 seven eArr)
      rfl rfl (compoundNC_nil_right _ _)
      (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeU7) (by simp))
      (.int (.inl rfl) rfl rfl) rfl rfl
      (by
        have h1 : wrapU 32 (convInt T .uint 7 + 1) = 8 := by decide
        have h2 : convInt T .uint 8 = 8 := by decide
        show Conv _ _ _ _ _ _ (.int (wrapU 32 (convInt T .uint 7 + 1))) _ (.int 8)
        rw [h1, ← h2]; exact .int (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
      (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by simp [WriteClash]),
    Mem.setBytes (blk 8 seven eArr) 4 ((bytesOfInt 4 8).map .int), by simp [Mem.update, Mem.commit, mem], by decide⟩

def einc : RExpr := .op (.incDec false true (lv eTy) (.unsigned 32) uintTy false) eTy [.loc (.blk 0 4 .whole) []]

/-- **`v++` on an enumerated `v` holding 7** reads 7 and stores 8, in the
compatible kind `unsigned int` (`Red.incDec` through `intKindIn`). -/
theorem enum_inc_steps : ∃ m' fp, Red ctx einc (mem 8 seven eArr) (.val (.int 7) fp) m' :=
  ⟨_, _, .incDec (c := .int 4 false) (al := 4) (kl := .uint) (kc := .uint) (r := 8) (x := 7) rfl rfl rfl rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeU7) (by simp)) (by decide)
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

/-! ### Volatile accesses

`SemTestsVolatile`'s `mem 8 seven` with its default declared type, a
volatile object, read and written through a `volatile enum U` lvalue. -/

def veload : RExpr := .op (.conv .lvalue (lv veTy) false false []) eTy [.loc (.blk 0 4 .whole) []]
def vestore : RExpr := .op (.assign (lv veTy) (rv eTy)) eTy [.loc (.blk 0 4 .whole) [], .val (.int 5) []]

/-- An enumerated value as an ABI value is its compatible type's
(`VolAbi.enum`): `enum U`'s 7 is 32 bits. -/
theorem vol_enum_abi (m : Mem) : VolAbi T unitE.enums m (.enum 0) (.int 7) m (.mk 32 7) :=
  .enum rfl (.int rfl)

/-- ... and so the width of the event is the compatible type's, not
`int`'s: 128 bits for `enum W : __int128`, 16 for a `short`-compatible
one. -/
theorem vol_wenum_abi (m : Mem) : VolAbi T unitE.enums m (.enum 5) (.int 7) m (.mk 128 7) :=
  .enum rfl (.int rfl)

theorem vol_shenum_abi (m : Mem) :
    VolAbi T #[{ SemTestsEnumConv.eU with compatible := .short }] m (.enum 0) (.int 7) m (.mk 16 7) :=
  .enum rfl (.int rfl)

/-- **A volatile enumerated read has its compatible type's event**: the
address 20 and the 32-bit value 7. -/
theorem vol_enum_read_event :
    ∃ fp, VolStep LE act0 veload (mem 8 seven) (.vol false 20 (.mk 32 7)) (.val (.int 7) fp) (mem 8 seven) :=
  ⟨_, .load (c := .int 4 false) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeU7) (by simp))
    (by simp [WriteClash]) (reveal16 (off := 4)) (.enum rfl (.int rfl))⟩

/-- **And a volatile enumerated store** `v = 5`: the event has the value
written, which the object then holds. -/
theorem vol_enum_store_event :
    ∃ fp m', VolStep LE act0 vestore (mem 8 zeros) (.vol true 20 (.mk 32 5)) (.val (.int 5) fp) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 5, .int 0, .int 0, .int 0] := by
  refine ⟨_, _, .store (c := .int 4 false) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl noConflict_nil
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) ?_ (.known rfl rfl rfl) (.enum rfl (.int rfl)), ?_⟩
  · rintro ⟨x, hx, -⟩; simp at hx
  · intro blk' h
    simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
    subst h
    decide

def vsTy : QualType := qe 1 { volatile := true }
/-- `v += 3` on a `volatile enum S v` (compatible with `int`), in `int`. -/
def vsadd : RExpr :=
  .op (.compoundAssign .add (.signed 32) (lv vsTy) (rv (.mk (.int .int) {} none)) (.mk (.int .int) {} none)
    .usualArith .assign false) (qe 1) [.loc (.blk 0 4 .whole) [], .val (.int 3) []]

/-- **A volatile enumerated `v += 3`** (`VolRMW.compound`, 6.5.16.2p3) reads
7 and writes 10, each with the event of the compatible type's width (32
bits) at 20, and the object then holds 10. -/
theorem vol_senum_add_events :
    ∃ fp m', VolRMW T unitE.enums unitE vsadd (mem 8 seven) [.vol false 20 (.mk 32 7), .vol true 20 (.mk 32 10)]
      (.val (.int 10) fp) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 10, .int 0, .int 0, .int 0] := by
  refine ⟨_, _, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (SemTestsVolRMW.compoundNC_of SemTestsVolRMW.noConflict_rd)
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl SemTestsVolatile.decode7) (by simp)) (reveal16 (off := 4))
    (.enum rfl (.int rfl))
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (SemTestsVolRMW.noClash_nil _) (.enum rfl (.int rfl)), ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-- **`++` of a volatile enumerated lvalue is a read-modify-write**
(`VolRMWRedex`, through `intKindIn`); before E2a it was none. -/
theorem vol_enum_rmw_redex :
    VolRMWRedex T unitE.enums (.op (.incDec false true (lv veTy) (.unsigned 32) uintTy false) eTy [.loc (.blk 0 4 .whole) []]) :=
  ⟨rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end VerifiedCC.C.SemTestsEnumAccess
