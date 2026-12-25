/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsCompLitBase

/-!
# Semantics tests of inherited volatility in initialisation

A member of a volatile structure is volatile (C11 6.5.2.3p3, 6.7.3p6),
though its declared type has no qualifier, so its initialisation is a
volatile write, with its event: an explicit initialiser's
(`Step.initStore`, `inheritVol`, then `Step.initVol`) and the implicit
zero of a member left out (`Step.initZeroVol`, `volAbove`), which has no
silent step (`Step.initZero` asks `inheritsVol` false of a scalar),
while a structure or union inside a volatile object is still zeroed by
one plain write (`Step.initZero`; no structure split yet). A compound
literal's store inside a volatile object has no rule (`Red.litStore`
asks `volAbove` false; `Red.litStart` refuses such a literal already).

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

/-- **A member's store in a volatile structure writes a volatile
member** (`volatile struct pt s = { .x = e };`): the store's frame has
the member's type with the inherited qualifier, `volatile int`
(`Step.initStore`, `inheritVol`), and its write is a volatile write, at
20 (16 plus `x`'s offset 4), with its event (`Step.initVol`). -/
theorem vol_member_store_event (E : EnvSpec) (log : List Event) (k : Cont) (e : Ast.Expr) :
    Step LS E log (.stmt .null (.initRest 0 vptTy [.store #[.member 0 1] e] k) act [] sMem) none
        (.expr (.src e) (.init 0 4 vintTy) (.initRest 0 vptTy [] k) act [] sMem) ∧
      ∃ m', Step LS E log (.expr (.val (.int 1) []) (.init 0 4 vintTy) k act [] sMem)
        (some (.vol true 20 (.mk 32 1))) (.stmt .null k act [] m') :=
  ⟨.initStore (off := 4) (sty := intTy) rfl,
    ⟨_, .initVol (c := .int 4 true) (al := 4) (base := 16) rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ 0 _ 4 4 rfl (by decide) (by decide))) rfl rfl)
      (.known rfl rfl rfl) (.int rfl)⟩⟩

/-- **The zero of a member left out of a volatile structure's
initialiser is a volatile write** (`volatile struct pt s = { .x = 1 };`
zeroes `y`): of zero, 64 bits at 24 (16 plus `y`'s offset 8), with its
event (`Step.initZeroVol`, by `volAbove`: `y`'s own type has no
qualifier). -/
theorem vol_member_zero_event (E : EnvSpec) (log : List Event) (k : Cont) :
    ∃ m', Step LS E log (.stmt .null (.initRest 0 vptTy [.zero #[.member 0 2]] k) act [] sMem)
      (some (.vol true 24 (.mk 64 0))) (.stmt .null (.initRest 0 vptTy [] k) act [] m') :=
  ⟨_, .initZeroVol (off := 8) (sty := longTy) (n := 8) (base := 16) (blk := sBlk) rfl (.inr rfl) id rfl rfl
    rfl (by decide) rfl (.known rfl rfl rfl) (fun h => by cases h)⟩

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

/-- `volatile struct pt a[2]`. -/
def vpt2Ty : QualType := .mk (.array SemTestsStructs.ptTy (.fixed 2)) { volatile := true } none

/-- The block of `volatile struct pt a[2]`: 32 bytes, aligned to 8,
revealed at 16, not exposed. -/
def aBlk : Block := blk0 (LS.declTy 0 vpt2Ty) 32 8 (.object true) .unit (some 16) false

def aMem : Mem := mem1 aBlk

/-- **A structure inside a volatile object is zeroed by one plain
write**, as before inherited volatility (`Step.initZero`, which a
structure or union meets whatever its volatility: there is no split of
a structure into its members' zero steps yet, issue #1498): `volatile
struct pt a[2] = { ... }` zeroes an omitted `a[1]`, 16 bytes at 16, with
no event. -/
theorem vol_struct_zero_plain (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LS E log (.stmt .null (.initRest 0 vpt2Ty [.zero #[.element 1]] k) act [] aMem) none
      (.stmt .null (.initRest 0 vpt2Ty [] k) act []
        (aMem.update 0 (Mem.setBytes aBlk 16 (List.replicate 16 (.int 0))))) :=
  .initZero (off := 16) (sty := SemTestsStructs.ptTy) (n := 16) rfl rfl (.inr ⟨0, rfl⟩) rfl rfl rfl (by decide)

/-- The store of `(volatile struct pt){ .x = 1 }`. -/
def stX : InitStep := .store #[.member 0 1] (ex (.intConst 1))

/-- **A compound literal's member store inside a volatile object has no
rule** (`Red.litStore` asks `volAbove` false, as `Step.initZero` does):
in `(volatile struct pt){ .x = 1 }` with the value 1 held, no step
stores it, a plain write to a volatile member. -/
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

end VerifiedCC.C.SemTestsVolInherit
