/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsEnumConv
import VerifiedCC.C.SemTestsIndet
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.WritableTactics

/-!
# Accesses of the enumerated types (docs/design/ENUMS.md, E2a)

A complete enumerated type wider than a byte has its compatible integer
type's chunk (`chunkOf`, C17 6.7.2.2p4: GCC gives it that type's
representation), so its objects are loaded and stored as that type's,
volatile ones with that type's events (`VolAbi.enum`), and `++`/`--` and
the integer compound assignments read its kind through `intKindIn`.
Each test below fails on the rules before E2a, where an enumerated type
had no chunk (so no access, `accessOf`), `VolAbi` no enumerated case,
and `Red.incDec` and the compound domain asked `.int`.

The unit is `SemTestsEnumConv.unitE`: `enum U` (entry 0, compatible with
`unsigned int`), `S` (1, `int`), packed `P` (2, `unsigned char`), the
incomplete `F` (3), C23 `enum B : bool` (4), `W : __int128` (5) and
packed `C` (6, `signed char`).

* the access: `access_enum`, `access_senum`, `access_wenum`; still none
  for a one-byte enum (ruling 5, E5's), the `bool`-backed one and an
  incomplete one: `access_penum_none`, `access_cenum_none`,
  `access_benum_none`, `access_fenum_none`, `access_bits_enum_none`;
* loads and stores (6.3.2.1p2, 6.5.16.1p2): `enum_load_steps`,
  `enum_store_steps`, `senum_load_negative`;
* an indeterminate enumerated object (#574, `Mem.LoadV.wide`):
  `enum_read_picks`;
* `++`/`--` (6.5.2.4, 6.5.3.1): `enum_inc_steps`, `enum_incDec_inSlice`,
  `incomplete_incDec_not_inSlice`; compound assignment's domain:
  `enum_compound_inSlice`, and GNU `v += p`'s: `enum_intPtrAdd_inSlice`;
* volatile accesses (5.1.2.3p6, 6.7.3p7): `vol_enum_read_event`,
  `vol_enum_store_event`, `vol_enum_rmw_redex`, `vol_enum_abi`.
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

/-- A one-byte enum has no access yet (ruling 5: its loads and stores
are E5's). -/
theorem access_penum_none : accessOf T unitE.enums (qe 2) = none := rfl
theorem access_cenum_none : accessOf T unitE.enums (qe 6) = none := rfl
/-- Nor has C23 `enum B : bool`, a one-byte enum too. -/
theorem access_benum_none : accessOf T unitE.enums (qe 4) = none := rfl
/-- An incomplete enum has none: its compatible type is not known. -/
theorem access_fenum_none : accessOf T unitE.enums (qe 3) = none := rfl

/-- A hand-built entry whose compatible type is bit-precise
(`_BitInt(32)`, which no C23 enumeration may have as its underlying
type) has none either, as `_BitInt(32)` itself has no chunk. -/
theorem access_bits_enum_none :
    accessOf T #[{ SemTestsEnumConv.eU with compatible := .bits true 32 }] (qe 0) = none := rfl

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

/-- **A store to an enumerated object is its compatible type's**
(6.5.16.1p2): 1 is written as four bytes at offset 4. -/
theorem enum_store_steps : ∃ m' fp, Red ctx estore (mem 8 seven eArr) (.val (.int 1) fp) m' :=
  ⟨_, _, .assign (c := .int 4 false) (al := 4) (b := 0) (off := 4) rfl rfl noConflict_nil
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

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

/-- `int *p`, the pointer operand of GNU `v += p`. -/
def pE : Ast.Expr := .mk (.var (.local "p")) (.mk (.pointer (.mk (.int .int) {} none)) {} none) .rvalue default

/-- **So is GNU `v += p` on an enumerated `v`** (`Red.intPtrAdd`, through
`intKindIn`). -/
theorem enum_intPtrAdd_inSlice :
    NodeInSlice T unitE.enums (.intPtrAddAssign (lv eTy) pE 4 .pointerToInt) eTy :=
  ⟨rfl, rfl, ⟨_, rfl⟩, .inl rfl, _, rfl, fun _ h => by cases h⟩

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

/-- **`++` of a volatile enumerated lvalue is a read-modify-write**
(`VolRMWRedex`, through `intKindIn`); before E2a it was none. -/
theorem vol_enum_rmw_redex :
    VolRMWRedex T unitE.enums (.op (.incDec false true (lv veTy) (.unsigned 32) uintTy false) eTy [.loc (.blk 0 4 .whole) []]) :=
  ⟨rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end VerifiedCC.C.SemTestsEnumAccess
