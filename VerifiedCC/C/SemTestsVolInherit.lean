/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsCompLitBase
import VerifiedCCSpec.Frontend.Typed

/-!
# Semantics tests of inherited volatility in initialisation

A member of a volatile structure has volatile-qualified type (C17
6.5.2.3p3), though its declared type has no qualifier. A write to a
volatile object is an access that the implementation accounts for
(5.1.2.3p6, 6.7.3p8, where what is an access is implementation-defined),
and this model makes it an event. For the supported scalar members
tested here, the initialisation is a volatile write with its event:
- an explicit initialiser's (`Step.initStore`, `inheritVol`, then
  `Step.initVol`), in turn or held (`Step.initSlotsHeld`);
- the implicit zero of a member left out (`Step.initZeroVol`,
  `volAbove`), which has no silent step (`Step.initZero` asks
  `inheritsVol` false of a scalar).

An array member is split into its elements (`Step.initZeroSplit`,
`Step.initSlotsSplit`). The exceptions are also tested:
- a complex or `nullptr_t` member keeps its declared type;
- a structure or union inside a volatile object is still zeroed by one
  plain write (`Step.initZero`; no structure split yet, #1498).

A compound literal's store or zero inside a volatile object has no rule
(`Red.litStore`, `Red.litZero` and `Red.litZeroAgg` ask `volAbove`
false), tested in synthetic held states (`Red.litStart` and
`Red.litStartAgg` refuse such a literal already).

The object is `volatile struct pt s` (`SemTestsStructs.ptComp`: `char c`
at 0, `int x` at 4, `long y` at 8; 16 bytes), block 0, revealed at 16.
Like `SemTests.lean`, the tests import only the definitions and their
fixtures, none of which proves a step.
-/

namespace VerifiedCC.C.SemTestsVolInherit

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy ex blk0 mem1)
open VerifiedCC.C.SemTestsStructs (longTy)
open VerifiedCC.C.SemTestsR1 (aligned_of)
open VerifiedCC.C.SemTestsCompLit (LS XL lvOf litN litName litMem slots_nil)

def vintTy : QualType := .mk (.int .int) { volatile := true } none
/-- `volatile struct pt`. -/
def vptTy : QualType := .mk (.composite 0) { volatile := true } none

def act : Act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none }

/-- The block of `volatile struct pt s`: 16 bytes, aligned to 8, revealed
at 16, not exposed. -/
def sBlk : Block := blk0 (LS.declTy 0 vptTy) 16 8 (.object true) .unit (some 16) false

def sMem : Mem := mem1 sBlk

/-- The block of `volatile struct pt s` holding 7 in every byte, so
that a write's bytes show (`sBlk`'s are zero). -/
def s7Blk : Block := blk0 (LS.declTy 0 vptTy) 16 8 (.object true) .unit (some 16) false (.int 7)

def s7Mem : Mem := mem1 s7Blk

/-- **A member's store in a volatile structure writes a volatile
member** (`volatile struct pt s = { .x = e };`): the store's frame has
the member's type with the inherited qualifier, `volatile int`
(`Step.initStore`, `inheritVol`), and its write is a volatile write, at
20 (16 plus `x`'s offset 4), with its event (`Step.initVol`), of the
bytes of 1 at offset 4, the bytes around them kept. -/
theorem vol_member_store_event (E : EnvSpec) (log : List Event) (k : Cont) (e : Ast.Expr) :
    Step LS E log (.stmt .null (.initRest 0 vptTy [.store #[.member 0 1] e] k) act [] s7Mem) none
        (.expr (.src e) (.init 0 4 vintTy) (.initRest 0 vptTy [] k) act [] s7Mem) ∧
      Step LS E log (.expr (.val (.int 1) []) (.init 0 4 vintTy) k act [] s7Mem)
        (some (.vol true 20 (.mk 32 1)))
        (.stmt .null k act [] (s7Mem.update 0 (Mem.setBytes s7Blk 4 ((bytesOfInt 4 1).map .int)))) ∧
      Mem.getBytes (Mem.setBytes s7Blk 4 ((bytesOfInt 4 1).map .int)) 0 16 =
        List.replicate 4 (.int 7) ++ [.int 1, .int 0, .int 0, .int 0] ++ List.replicate 8 (.int 7) :=
  ⟨.initStore (off := 4) (sty := intTy) rfl,
    .initVol (c := .int 4 true) (al := 4) (base := 16) rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ 0 _ 4 4 rfl (by decide) (by decide))) rfl rfl)
      (.known rfl rfl rfl) (.int rfl), by decide⟩

/-- **The zero of a member left out of a volatile structure's
initialiser is a volatile write** (`volatile struct pt s = { .x = 1 };`
zeroes `y`): of zero, 64 bits at 24 (16 plus `y`'s offset 8), with its
event (`Step.initZeroVol`, by `volAbove`: `y`'s own type has no
qualifier), and it zeroes `y`'s 8 bytes, the bytes before them kept. -/
theorem vol_member_zero_event (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LS E log (.stmt .null (.initRest 0 vptTy [.zero #[.member 0 2]] k) act [] s7Mem)
      (some (.vol true 24 (.mk 64 0)))
      (.stmt .null (.initRest 0 vptTy [] k) act []
        (s7Mem.update 0 (Mem.setBytes s7Blk 8 (List.replicate 8 (.int 0))))) ∧
    Mem.getBytes (Mem.setBytes s7Blk 8 (List.replicate 8 (.int 0))) 0 16 =
      List.replicate 8 (.int 7) ++ List.replicate 8 (.int 0) :=
  ⟨.initZeroVol (off := 8) (sty := longTy) (n := 8) (base := 16) (blk := s7Blk) rfl (.inr rfl) id rfl rfl
    rfl (by decide) rfl (.known rfl rfl rfl) (fun h => by cases h), by decide⟩

/-- **A held member's store in a volatile structure is as volatile**:
`initSlotsHeld` stores the value evaluated early at the inherited type,
`volatile int` (whose write is then the volatile write of
`vol_member_store_event`). -/
theorem vol_member_held_store (E : EnvSpec) (log : List Event) (k : Cont) (e : Ast.Expr) :
    Step LS E log (.stmt .null (.initSlots 0 vptTy [.held #[.member 0 1] e (.int 1) []] k) act [] s7Mem) none
        (.expr (.val (.int 1) []) (.init 0 4 vintTy) (.initSlots 0 vptTy [] k) act [] s7Mem) ∧
      Step LS E log (.expr (.val (.int 1) []) (.init 0 4 vintTy) (.initSlots 0 vptTy [] k) act [] s7Mem)
        (some (.vol true 20 (.mk 32 1)))
        (.stmt .null (.initSlots 0 vptTy [] k) act [] (s7Mem.update 0 (Mem.setBytes s7Blk 4 ((bytesOfInt 4 1).map .int)))) :=
  ⟨.initSlotsHeld (off := 4) (sty := intTy) rfl, (vol_member_store_event E log (.initSlots 0 vptTy [] k) e).2.1⟩

/-- A block that is alive and revealed stays revealed once written. -/
theorem reveal_update {m : Mem} {b : BlockId} {bk : Block} {a off : Nat} {bs : List AByte}
    (hal : bk.alive) (ha : bk.addr = some a) :
    ∃ m₁ base, (m.update b (Mem.setBytes bk off bs)).Reveal b m₁ base :=
  ⟨_, _, .known (blk := Mem.setBytes bk off bs) (by simp [Mem.update]) (by simpa [Mem.setBytes] using hal)
    (by simpa [Mem.setBytes] using ha)⟩

/-- **Nor is that zero silent**: it has no step without its event
(`Step.initZero` asks that the member inherit no qualifier,
`inheritsVol`; `Step.initZeroVolUB` that the object have no address
left). -/
theorem vol_member_zero_not_silent (E : EnvSpec) (log : List Event) (k : Cont) (s : State) :
    ¬ Step LS E log (.stmt .null (.initRest 0 vptTy [.zero #[.member 0 2]] k) act [] sMem) none s := by
  intro h
  cases h with
  | initZeroBF hsub => simp [bfSubobject, vptTy, LS, Linked.comps, act, SemTestsStructs.P, SemTestsStructs.cs,
      SemTestsStructs.ptComp] at hsub
  | initZeroBFUB hsub => simp [bfSubobject, vptTy, LS, Linked.comps, act, SemTestsStructs.P, SemTestsStructs.cs,
      SemTestsStructs.ptComp] at hsub
  | initZero hsub _ hinh =>
    cases hsub.symm.trans (rfl : subobject LS.target (LS.comps act.unit) (LS.enums act.unit) vptTy
      [.member 0 2] = some (8, longTy))
    rcases hinh with h | ⟨_, h⟩
    · exact absurd h (by decide)
    · cases h
  | initZeroSplit hsub ht =>
    cases hsub.symm.trans (rfl : subobject LS.target (LS.comps act.unit) (LS.enums act.unit) vptTy
      [.member 0 2] = some (8, longTy))
    cases ht
  | initZeroVolUB _ _ _ _ hb hal _ _ _ hn =>
    simp only [sMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    exact hn (reveal_update (m := sMem) hal rfl)

/-- A synthetic `volatile struct pt[2]` with the qualifier on the array
node, not on its elements, as the frontend gives `volatile struct pt
a[2]` (C17 6.7.3p10): a literal's object whose elements, unqualified
structures, are inside a volatile object. -/
def vpt2Ty : QualType := .mk (.array SemTestsStructs.ptTy (.fixed 2)) { volatile := true } none

/-- The store of `(volatile struct pt){ .x = 1 }`. -/
def stX : InitStep := .store #[.member 0 1] (ex (.intConst 1))

/-- **A compound literal's member store inside a volatile object has no
rule** (`Red.litStore` asks `volAbove` false): in a synthetic held state
of `(volatile struct pt){ .x = 1 }` with the value 1 held, no step
stores it, a plain write to a volatile member. (No such state is
reached: `Red.litStart` refuses a literal with a volatile part.) -/
theorem lit_vol_member_store_stuck (fp : Footprint) :
    ¬ ∃ r' m', Red (XL vptTy) (.op (litN #[stX]) vptTy [.val .void fp, .val (.int 1) []]) (litMem vptTy 16) r' m' := by
  rintro ⟨r', m', h⟩
  have e : (XL vptTy).act.localVar litName = some (lvOf vptTy) := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | @litPickBF x steps hs ty fp m lv path e off bf i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | litStore _ hl hs _ _ _ hva =>
    rw [e] at hl; cases hl
    simp [stX] at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact absurd hva (by decide)
  | litZero _ _ hs => simp [stX] at hs
  | litZeroAgg _ _ hs => simp [stX] at hs
  | litString _ _ hs => simp [stX] at hs
  | litStoreBF _ hl hs hbf =>
    rw [e] at hl; cases hl
    simp [stX] at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    simp [bfSubobject, lvOf, vptTy, XL, LS, Linked.comps, SemTestsStructs.P, SemTestsStructs.cs,
      SemTestsStructs.ptComp] at hbf
  | litBFIndet _ hl hs hbf =>
    rw [e] at hl; cases hl
    simp [stX] at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    simp [bfSubobject, lvOf, vptTy, XL, LS, Linked.comps, SemTestsStructs.P, SemTestsStructs.cs,
      SemTestsStructs.ptComp] at hbf
  | litZeroBF _ _ hs => simp [stX] at hs
  | vmStride hk => simp [vmStride, litN] at hk

/-- The zero step of `y` in `(volatile struct pt){ .x = 1 }`. -/
def zY : InitStep := .zero #[.member 0 2]

/-- **Nor has a literal's member zero inside a volatile object**
(`Red.litZero` asks `volAbove` false): in a synthetic held state of
`(volatile struct pt){ .x = 1 }`, the omitted `long y`, aligned in a
live block, is not zeroed by a plain write. -/
theorem lit_vol_member_zero_stuck (fp : Footprint) :
    ¬ ∃ r' m', Red (XL vptTy) (.op (litN #[zY]) vptTy [.val .void fp, .val .void []]) (litMem vptTy 16) r' m' := by
  rintro ⟨r', m', h⟩
  have e : (XL vptTy).act.localVar litName = some (lvOf vptTy) := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | @litPickBF x steps hs ty fp m lv path e off bf i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | litStore _ _ hs => simp [zY] at hs
  | litZero _ hl hs _ _ hva =>
    rw [e] at hl; cases hl
    simp [zY] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact absurd hva (by decide)
  | litZeroAgg _ hl hs _ _ hva =>
    rw [e] at hl; cases hl
    simp [zY] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact absurd hva (by decide)
  | litString _ _ hs => simp [zY] at hs
  | litBFIndet _ _ hs => simp [zY] at hs
  | litZeroBF _ hl hs hbf =>
    rw [e] at hl; cases hl
    simp [zY] at hs; obtain ⟨rfl, rfl⟩ := hs
    simp [bfSubobject, lvOf, vptTy, XL, LS, Linked.comps, SemTestsStructs.P, SemTestsStructs.cs,
      SemTestsStructs.ptComp] at hbf
  | vmStride hk => simp [vmStride, litN] at hk

/-- The zero step of the second element of the literal of `vpt2Ty`. -/
def zE1 : InitStep := .zero #[.element 1]

/-- **Nor has a literal's structure zero inside a volatile object**
(`Red.litZeroAgg` asks `volAbove` false): in a synthetic held state of a
literal of `vpt2Ty`, its unqualified `struct pt` element 1 is not zeroed
by a plain write. -/
theorem lit_vol_struct_zero_stuck (fp : Footprint) :
    ¬ ∃ r' m', Red (XL vpt2Ty) (.op (litN #[zE1]) vpt2Ty [.val .void fp, .val .void []]) (litMem vpt2Ty 32) r' m' := by
  rintro ⟨r', m', h⟩
  have e : (XL vpt2Ty).act.localVar litName = some (lvOf vpt2Ty) := rfl
  cases h with
  | pendLift hl => simp [liftThrough, litN] at hl
  | @litPick x steps hs ty fp m lv path e off sty i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | @litPickBF x steps hs ty fp m lv path e off bf i _ _ hsl => rcases i with _ | _ | i <;> simp [litOpen] at hsl
  | litStore _ _ hs => simp [zE1] at hs
  | litZero _ hl hs _ _ hva =>
    rw [e] at hl; cases hl
    simp [zE1] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact absurd hva (by decide)
  | litZeroAgg _ hl hs _ _ hva =>
    rw [e] at hl; cases hl
    simp [zE1] at hs; obtain ⟨rfl, rfl⟩ := hs
    exact absurd hva (by decide)
  | litString _ _ hs => simp [zE1] at hs
  | litBFIndet _ _ hs => simp [zE1] at hs
  | litZeroBF _ hl hs hbf =>
    rw [e] at hl; cases hl
    simp [zE1] at hs; obtain ⟨rfl, rfl⟩ := hs
    simp [bfSubobject, lvOf, vpt2Ty, XL, LS, Linked.comps, SemTestsStructs.P, SemTestsStructs.cs,
      SemTestsStructs.ptComp] at hbf
  | vmStride hk => simp [vmStride, litN] at hk

/-! ### Arrays, unions, the scalar exceptions and structures in a volatile structure

A second unit: `SemTestsStructs.cs` (`struct pt` at 0, `union u { int
i; char c; }` at 3) and

* `struct ar { int m[2][2]; int n; }` at 4 (`m` at 0, `n` at 16; 20 bytes);
* `struct w { int n; struct pt p; }` at 5 (`p` at 8; 24 bytes);
* `struct cz { double _Complex z; nullptr_t q; }` at 6 (`q` at 16; 24 bytes);
* `union vu { int i; volatile int j; }` at 7 (4 bytes).

Each object is `volatile` as declared, so its qualifier is on its own
type, as the frontend gives it. -/

def int22Ty : QualType := .mk (.array SemTestsCompLit.int2Ty (.fixed 2)) {} none
def cplxTy : QualType := .mk (.complex .double) {} none
def nullTy : QualType := .mk .nullptr {} none

def arComp : Composite :=
  { tag := some "ar", isUnion := false,
    members := #[{ name := some "m", type := int22Ty, offset := 0, align := 4 },
      { name := some "n", type := intTy, offset := 16, align := 4 }],
    size := 20, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def wComp : Composite :=
  { tag := some "w", isUnion := false,
    members := #[{ name := some "n", type := intTy, offset := 0, align := 4 },
      { name := some "p", type := SemTestsStructs.ptTy, offset := 8, align := 8 }],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def czComp : Composite :=
  { tag := some "cz", isUnion := false,
    members := #[{ name := some "z", type := cplxTy, offset := 0, align := 8 },
      { name := some "q", type := nullTy, offset := 16, align := 8 }],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def vuComp : Composite :=
  { tag := some "vu", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "j", type := vintTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def P2 : Program := { SemTestsStructs.P with composites := SemTestsStructs.cs ++ #[arComp, wComp, czComp, vuComp] }

def LV : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P2] }

/-- `volatile struct ar`, `volatile struct w`, `volatile struct cz`,
`volatile union u`, and the unqualified `union vu`. -/
def varTy : QualType := .mk (.composite 4) { volatile := true } none
def vwTy : QualType := .mk (.composite 5) { volatile := true } none
def vczTy : QualType := .mk (.composite 6) { volatile := true } none
def vuTy : QualType := .mk (.composite 3) { volatile := true } none
def uvuTy : QualType := .mk (.composite 7) {} none

/-- The block of an object of type `ty` in `LV`'s unit: `size` bytes,
aligned to 8, revealed at 16, each byte 7. -/
def vBlk (ty : QualType) (size : Nat) : Block := blk0 (LV.declTy 0 ty) size 8 (.object true) .unit (some 16) false (.int 7)

def vMem (ty : QualType) (size : Nat) : Mem := mem1 (vBlk ty size)

/-- **An array inside a volatile structure is zeroed element by element,
recursively, each a volatile write in order** (`volatile struct ar s =
{ .n = 1 };` zeroes `m`, whose type, `int[2][2]`, has no qualifier):
`Step.initZeroSplit` splits `m` into its rows and a row into its
elements (by `volAbove`), and the elements' zeros are volatile writes of
32 bits, `m[0][1]` at 20 and `m[1][0]` at 24 (16 plus 4 and 8). -/
theorem vol_member_array_split (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LV E log (.stmt .null (.initRest 0 varTy [.zero #[.member 4 0]] k) act [] (vMem varTy 20)) none
        (.stmt .null (.initRest 0 varTy [.zero #[.member 4 0, .element 0], .zero #[.member 4 0, .element 1]] k)
          act [] (vMem varTy 20)) ∧
      Step LV E log (.stmt .null (.initRest 0 varTy [.zero #[.member 4 0, .element 0], .zero #[.member 4 0, .element 1]] k)
          act [] (vMem varTy 20)) none
        (.stmt .null (.initRest 0 varTy [.zero #[.member 4 0, .element 0, .element 0],
          .zero #[.member 4 0, .element 0, .element 1], .zero #[.member 4 0, .element 1]] k) act [] (vMem varTy 20)) ∧
      Step LV E log (.stmt .null (.initRest 0 varTy [.zero #[.member 4 0, .element 0, .element 1]] k) act [] (vMem varTy 20))
        (some (.vol true 20 (.mk 32 0)))
        (.stmt .null (.initRest 0 varTy [] k) act []
          ((vMem varTy 20).update 0 (Mem.setBytes (vBlk varTy 20) 4 (List.replicate 4 (.int 0))))) ∧
      Step LV E log (.stmt .null (.initRest 0 varTy [.zero #[.member 4 0, .element 1, .element 0]] k) act [] (vMem varTy 20))
        (some (.vol true 24 (.mk 32 0)))
        (.stmt .null (.initRest 0 varTy [] k) act []
          ((vMem varTy 20).update 0 (Mem.setBytes (vBlk varTy 20) 8 (List.replicate 4 (.int 0))))) :=
  ⟨.initZeroSplit (off := 0) (sty := int22Ty) rfl rfl (.inr rfl),
    .initZeroSplit (off := 0) (sty := SemTestsCompLit.int2Ty) rfl rfl (.inr rfl),
    .initZeroVol (off := 4) (sty := intTy) (n := 4) (base := 16) (blk := vBlk varTy 20) rfl (.inr rfl) id rfl rfl
      rfl (by decide) rfl (.known rfl rfl rfl) (fun h => by cases h),
    .initZeroVol (off := 8) (sty := intTy) (n := 4) (base := 16) (blk := vBlk varTy 20) rfl (.inr rfl) id rfl rfl
      rfl (by decide) rfl (.known rfl rfl rfl) (fun h => by cases h)⟩

/-- **Among the slots, the array is split in place** (`Step.initSlotsSplit`,
by `volAbove`): its elements' zero steps take its slot, before the
pending store to `n`, which may still be evaluated between their writes
(`Step.initSlotsEarly`, C17 6.7.9p23). -/
theorem vol_member_array_slots_split (E : EnvSpec) (log : List Event) (k : Cont) (e : Ast.Expr)
    (hr : ¬ RangeTemp [.zero #[.member 4 0, .element 0], .zero #[.member 4 0, .element 1], .store #[.member 4 1] e])
    (hc : convAtWrite e = false) :
    Step LV E log (.stmt .null (.initSlots 0 varTy [.step (.zero #[.member 4 0]), .step (.store #[.member 4 1] e)] k)
        act [] (vMem varTy 20)) none
      (.stmt .null (.initSlots 0 varTy [.step (.zero #[.member 4 0, .element 0]), .step (.zero #[.member 4 0, .element 1]),
        .step (.store #[.member 4 1] e)] k) act [] (vMem varTy 20)) ∧
    Step LV E log (.stmt .null (.initSlots 0 varTy [.step (.zero #[.member 4 0, .element 0]),
        .step (.zero #[.member 4 0, .element 1]), .step (.store #[.member 4 1] e)] k) act [] (vMem varTy 20)) none
      (.expr (.src e) (.initHold 0 varTy [.step (.zero #[.member 4 0, .element 0]), .step (.zero #[.member 4 0, .element 1])]
        #[.member 4 1] e []) k act [] (vMem varTy 20)) :=
  ⟨.initSlotsSplit (off := 0) (sty := int22Ty) rfl rfl (.inr rfl),
    .initSlotsEarly rfl (.inl ⟨16, intTy, rfl⟩) hr (fun h => by rw [hc] at h; cases h)⟩

/-- **A complex or `nullptr_t` member of a volatile structure keeps its
declared type** (`inheritsVol`'s exceptions: a volatile one has no
successful initialisation, `Step.initVolCplxUB`, `Step.initNullptr`):
`volatile struct cz c = { z, q };` stores `z` at `double _Complex` and
`q` at `nullptr_t`, and an omitted one is zeroed by one plain write
(`Step.initZero`), with no event. -/
theorem vol_member_cplx_nullptr_plain (E : EnvSpec) (log : List Event) (k : Cont) (e : Ast.Expr) :
    Step LV E log (.stmt .null (.initRest 0 vczTy [.store #[.member 6 0] e] k) act [] (vMem vczTy 24)) none
        (.expr (.src e) (.init 0 0 cplxTy) (.initRest 0 vczTy [] k) act [] (vMem vczTy 24)) ∧
      Step LV E log (.stmt .null (.initRest 0 vczTy [.store #[.member 6 1] e] k) act [] (vMem vczTy 24)) none
        (.expr (.src e) (.init 0 16 nullTy) (.initRest 0 vczTy [] k) act [] (vMem vczTy 24)) ∧
      Step LV E log (.stmt .null (.initRest 0 vczTy [.zero #[.member 6 0]] k) act [] (vMem vczTy 24)) none
        (.stmt .null (.initRest 0 vczTy [] k) act []
          ((vMem vczTy 24).update 0 (Mem.setBytes (vBlk vczTy 24) 0 (List.replicate 16 (.int 0))))) ∧
      Step LV E log (.stmt .null (.initRest 0 vczTy [.zero #[.member 6 1]] k) act [] (vMem vczTy 24)) none
        (.stmt .null (.initRest 0 vczTy [] k) act []
          ((vMem vczTy 24).update 0 (Mem.setBytes (vBlk vczTy 24) 16 (List.replicate 8 (.int 0))))) :=
  ⟨.initStore (off := 0) (sty := cplxTy) rfl, .initStore (off := 16) (sty := nullTy) rfl,
    .initZero (off := 0) (sty := cplxTy) (n := 16) rfl rfl (.inl rfl) rfl rfl rfl (by decide),
    .initZero (off := 16) (sty := nullTy) (n := 8) rfl rfl (.inl rfl) rfl rfl rfl (by decide)⟩

/-- **A union's selected member inherits the union's qualifier, and only
the path decides** (`volAbove` walks the path, not the other members):
in `volatile union u v = { .i = e };` the store is at `volatile int`;
in the unqualified `union vu w = { .i = e };` it is at `int`, though
the overlapping `j` is `volatile int`, and an omitted `i` there is one
plain zero (`Step.initZero`). -/
theorem vol_union_member_path (E : EnvSpec) (log : List Event) (k : Cont) (e : Ast.Expr) :
    Step LV E log (.stmt .null (.initRest 0 vuTy [.store #[.member 3 0] e] k) act [] (vMem vuTy 4)) none
        (.expr (.src e) (.init 0 0 vintTy) (.initRest 0 vuTy [] k) act [] (vMem vuTy 4)) ∧
      Step LV E log (.stmt .null (.initRest 0 uvuTy [.store #[.member 7 0] e] k) act [] (vMem uvuTy 4)) none
        (.expr (.src e) (.init 0 0 intTy) (.initRest 0 uvuTy [] k) act [] (vMem uvuTy 4)) ∧
      Step LV E log (.stmt .null (.initRest 0 uvuTy [.zero #[.member 7 0]] k) act [] (vMem uvuTy 4)) none
        (.stmt .null (.initRest 0 uvuTy [] k) act []
          ((vMem uvuTy 4).update 0 (Mem.setBytes (vBlk uvuTy 4) 0 (List.replicate 4 (.int 0))))) :=
  ⟨.initStore (off := 0) (sty := intTy) rfl, .initStore (off := 0) (sty := intTy) rfl,
    .initZero (off := 0) (sty := intTy) (n := 4) rfl rfl (.inl rfl) rfl rfl rfl (by decide)⟩

/-- **A structure inside a volatile object is zeroed by one plain
write**, as before inherited volatility (`Step.initZero`, which a
structure or union whose own type has no volatile qualifier meets
inside a volatile object: there is no split of a structure into its
members' zero steps yet, issue #1498): `volatile struct w s = { .n = 1
};` zeroes the omitted `p`, an unqualified `struct pt`, 16 bytes at 8,
with no event; the bytes before it are kept. -/
theorem vol_struct_zero_plain (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LV E log (.stmt .null (.initRest 0 vwTy [.zero #[.member 5 1]] k) act [] (vMem vwTy 24)) none
      (.stmt .null (.initRest 0 vwTy [] k) act []
        ((vMem vwTy 24).update 0 (Mem.setBytes (vBlk vwTy 24) 8 (List.replicate 16 (.int 0))))) ∧
    Mem.getBytes (Mem.setBytes (vBlk vwTy 24) 8 (List.replicate 16 (.int 0))) 0 24 =
      List.replicate 8 (.int 7) ++ List.replicate 16 (.int 0) :=
  ⟨.initZero (off := 8) (sty := SemTestsStructs.ptTy) (n := 16) rfl rfl (.inr ⟨0, rfl⟩) rfl rfl rfl (by decide),
    by decide⟩

/-! ### The checker's guards (`Typed.initStep`)

`Typed.initStep` refuses a store and a zero step into a member that
inherits the qualifier (`!inheritsVol`, `!volAbove`), with and without
floats and VLA typing, and admits the same steps into an unqualified
structure. -/

/-- The checker's context for `LV`'s unit. -/
def YT : Frontend.Typed.Ctx := { P := P2, vars := [] }

def one : Ast.Expr := ex (.intConst 1)

theorem typed_inherit_refused :
    Frontend.Typed.initStep YT vptTy (.store #[.member 0 1] one) = false ∧
    Frontend.Typed.initStep YT vptTy (.store #[.member 0 1] one) true = false ∧
    Frontend.Typed.initStep YT vptTy (.store #[.member 0 1] one) false true = false ∧
    Frontend.Typed.initStep YT vptTy (.zero #[.member 0 1]) = false ∧
    Frontend.Typed.initStep YT SemTestsStructs.ptTy (.store #[.member 0 1] one) = true ∧
    Frontend.Typed.initStep YT SemTestsStructs.ptTy (.store #[.member 0 1] one) true = true ∧
    Frontend.Typed.initStep YT SemTestsStructs.ptTy (.store #[.member 0 1] one) false true = true ∧
    Frontend.Typed.initStep YT SemTestsStructs.ptTy (.zero #[.member 0 1]) = true := by
  decide

end VerifiedCC.C.SemTestsVolInherit
