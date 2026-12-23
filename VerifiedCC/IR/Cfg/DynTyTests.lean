/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVla
import VerifiedCC.IR.Cfg.SemTests
import VerifiedCC.IR.Cfg.Flat
import VerifiedCC.C.SemTestsTyped
import VerifiedCC.C.SemTestsCharMember

/-!
# A dynamic slot's typed block, against C's (ruling Q-D)

docs/design/VLA.md section 4.1, docs/design/SUBOBJECT-PTR.md ruling Q-D:
a dynamic slot's allocation instantiates its template with the evaluated
dimensions and installs the instance as `Block.ty`: C's `vlaTy` where
the tables and unit are the C unit's and the dimensions the saved bounds
of every hole, as in each C/IR agreement fixture here (`dyn_shapes`,
`dyn_ptr_rows`, `dyn_union_unit1`, `dyn_zero_row`); the mismatch
fixtures supply too few or too many on purpose.

* `dyn_shapes`: `int a[n][m]` with `(n, m)` `(2, 3)` and `(3, 2)`, of
  equal byte size (24) and different shapes. In C (`Step.vlaAllocV`,
  the bounds in blocks 0 and 1) and in the IR (`Cfg.Step.dynAlloc` from
  the same memory, the template `int[•][•]` and the dimensions `[2, 3]`
  or `[3, 2]`) the new block is the same, `Block.ty` included
  (`int[2][3]` or `int[3][2]`); the two shapes' types differ (C17
  6.7.6.2p5, p6); and a rounding check, `dynRound (vlaBytes 24) = 32`.
* `dyn_ptr_rows`: `int (*p[m])[n]` with `m = 3`, `n = 5`, the second
  dimension read from a temporary: a bound behind a pointer, fixed in
  the instance as C's `vlaTy` fixes it (`int (*[3])[5]`), the same block
  as C's.
* `dyn_union_unit1`: `union u s[n]` with `n = 3` in unit 1, whose table
  holds the union: the size (12) and the declared type are read from the
  activation's unit's tables, the same block as C's.
* `dyn_zero_row`: `int a[n][0]` with `n = 3` (a zero-length row, a GNU
  extension: C17 6.7.6.2p1 asks a constant length above zero), of
  canonical size 0, a one-byte block (`vlaBytes`) of type `int[3][0]`,
  in C and in the IR, the same block.
* `dyn_cv_zero_row`: `const volatile int a[n][0]` (GNU, as above), every
  bit of its one reserved byte `const` and not volatile (`Leaf.tail`).
* `dyn_fixed_outer`, `dyn_atomic_ptr`, `dyn_fn_ret`: the holes below a
  fixed outer length (`int a[2][n]`), inside an atomic pointer
  (`_Atomic(P) a[n]` for `typedef int (*P)[m]`) and in a function's
  return type (`P (*a[n])(void)`), each block's `Block.ty` with every
  hole fixed.
* `dyn_negative_dim`: a negative dimension does not instantiate
  (`dynSnap`'s `0 ≤ d`), where `[0]` does.
* `dyn_shape_mismatch`: the size 24 with the dimensions `[2, 2]` (an
  instance of 16 bytes), with one dimension only, or with a dimension
  left over (`[2, 3, 99]`), and `int[•]` of `2 ^ 62 + 1` elements at the
  size 4 (the product is not taken modulo `2 ^ 64`) are undefined in the
  IR (`dynSnap` fails).
-/

namespace VerifiedCC.IR.Cfg.DynTyTests

open VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.C (Mem EnvSpec Footprint Cont bytesOfInt)
open VerifiedCC.C.SemTestsVla (LV ulongTy bnd vb actV m0 spread_m0 spread_alloc spread_set placeable
  sizeOk_of vla_size_empty lvZ vTy)
open VerifiedCC.C.SemTests (intTy T)
open VerifiedCC.C.SemTestsR1 (mainFd)
open LeanCFrontend.Ast (QualType LocalVar FunctionBody)

/-! ### C: two bounds -/

/-- The second bound's name. -/
def bnd₂ : String := "__vla_bound.1"

/-- `int a2[n][m]`, `n` the first bound, `m` the second. -/
def tNM : QualType := .mk (.array (.mk (.array intTy (.variable bnd₂)) {} none) (.variable bnd)) {} none

def lvNM : LocalVar := { name := "a2", type := tNM, align := 4, loc := default }
def vbNM : FunctionBody := { vb with locals := vb.locals.push lvNM }

/-- The activation: `n` in block 0, `m` in block 1. -/
def aNM : C.Act :=
  { actV with fn := mainFd vbNM, body := vbNM,
              locals := fun v => if v = bnd then some 0 else if v = bnd₂ then some 1 else none }

/-- The two bounds' blocks. -/
def mB : Mem :=
  ((C.Mem.empty.alloc 8 8 (LV.declTy 0 ulongTy) (.object true) .unit false).1.alloc 8 8 (LV.declTy 0 ulongTy)
    (.object true) .unit false).1

/-- Block `b` holding the bound `v`. -/
def setB (m : Mem) (b : C.BlockId) (v : Int) : Mem :=
  match m.blocks b with
  | some blk => (m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 ((bytesOfInt 8 v).map .int))
  | none => m

/-- `n = x`, `m = y`. -/
def mNM (x y : Int) : Mem := setB (setB mB 0 x) 1 y

theorem spread_mNM (x y : Int) : C.SemTestsVla.Spread (mNM x y) :=
  spread_set _ 1 _ _ (spread_set _ 0 _ _ (spread_alloc _ _ _ _ (spread_alloc _ _ _ _ (fun _ _ h => by cases h)
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) rfl) rfl

/-- `int[x][y]`. -/
def tXY (x y : Nat) : QualType := .mk (.array (.mk (.array intTy (.fixed y)) {} none) (.fixed x)) {} none

/-- C's block of `a2` at `n = x`, `m = y`: block 2, of the declared type
`vlaTy` gives. -/
def mC (x y : Nat) : Mem := ((mNM x y).alloc (4 * x * y) 16 (vTy LV aNM (mNM x y) lvNM) (.object true) .unit false).1

/-! ### The IR: the same function's tables -/

/-- The unit's tables, as the lowering gives a function (`ObjTables`). -/
def tbV : ObjTables := { target := T, comps := LV.comps 0, enums := LV.enums 0 }

/-- `int[•][•]`, the template of `a2` (slot 7), and `int[•][0]` (slot 8). -/
def tN0 : QualType := .mk (.array (.mk (.array intTy (.fixed 0)) {} none) (.variable bnd)) {} none

/-- `int[•]`, slot 9. -/
def tN1 : QualType := .mk (.array intTy (.variable bnd)) {} none

def fnNM : Func :=
  { SemTests.fn SemTests.intSig [(0, SemTests.blkRet none)] with
    tables := tbV, dyns := [{ id := 7, type := tNM }, { id := 8, type := tN0 }, { id := 9, type := tN1 }] }

/-- The IR's block: `allocDyn` with the instance of the template. -/
def mI (x y : Nat) : Mem := (allocDyn (mNM x y) (4 * x * y) (.object true) (tbV.declTy 0 (tXY x y))).1

/-- **`int a[n][m]` at `(2, 3)` and `(3, 2)`**: in C and in the IR the
same block, of 24 bytes in both, the declared types `int[2][3]` and
`int[3][2]`, which differ; and the rounding check `dynRound (vlaBytes
24) = 32` (the flat rule's reservation for either). -/
theorem dyn_shapes (E : EnvSpec) (log : List C.Event) (fp : Footprint) (k : Cont) (stk : List C.Frame) :
    (C.Step LV E log (.expr (.val (.int 24) fp) (.vlaAlloc "a2" 4) k aNM stk (mNM 2 3)) none
        (.stmt .null k (aNM.bind "a2" 2) stk (mC 2 3)) ∧
      C.Step LV E log (.expr (.val (.int 24) fp) (.vlaAlloc "a2" 4) k aNM stk (mNM 3 2)) none
        (.stmt .null k (aNM.bind "a2" 2) stk (mC 3 2))) ∧
    ((∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 7 (SemTests.sz 24) [SemTests.sz 2, SemTests.sz 3]] (.ret none)
        (SemTests.act fnNM Temps.init) [] (mNM 2 3)) none (.run [] (.ret none) a' [] (mI 2 3))) ∧
      ∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 7 (SemTests.sz 24) [SemTests.sz 3, SemTests.sz 2]] (.ret none)
        (SemTests.act fnNM Temps.init) [] (mNM 3 2)) none (.run [] (.ret none) a' [] (mI 3 2))) ∧
    mI 2 3 = mC 2 3 ∧ mI 3 2 = mC 3 2 ∧
    ((mI 2 3).blocks 2).map (·.ty) = some (LV.declTy 0 (tXY 2 3)) ∧
    ((mI 3 2).blocks 2).map (·.ty) = some (LV.declTy 0 (tXY 3 2)) ∧ tXY 2 3 ≠ tXY 3 2 ∧
    ((mI 2 3).blocks 2).map (·.size) = some 24 ∧ ((mI 3 2).blocks 2).map (·.size) = some 24 ∧
    Cfg.dynRound (C.vlaBytes 24) = 32 :=
  ⟨⟨.vlaAllocV (lv := lvNM) rfl (sizeOk_of rfl rfl rfl (by decide))
      (placeable _ 24 16 _ rfl (spread_mNM 2 3) (by decide) (by decide) (by decide)),
    .vlaAllocV (lv := lvNM) rfl (sizeOk_of rfl rfl rfl (by decide))
      (placeable _ 24 16 _ rfl (spread_mNM 3 2) (by decide) (by decide) (by decide))⟩,
    ⟨⟨_, .dynAlloc (sz := 24) (d := { id := 7, type := tNM }) rfl rfl rfl rfl
      (placeable _ _ 16 _ rfl (spread_mNM 2 3) (by decide) (by decide) (by decide))⟩,
     ⟨_, .dynAlloc (sz := 24) (d := { id := 7, type := tNM }) rfl rfl rfl rfl
      (placeable _ _ 16 _ rfl (spread_mNM 3 2) (by decide) (by decide) (by decide))⟩⟩,
    rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- **`int a[n][0]` with `n = 3`** (a GNU zero-length row, C17 6.7.6.2p1
asks a constant length above zero): the canonical size 0, a one-byte
block (`vlaBytes`) of type `int[3][0]`, the same in C (`lvZ`, the bound
in block 0 holding 3) and in the IR (the template `int[•][0]`, slot
8). -/
theorem dyn_zero_row (E : EnvSpec) (log : List C.Event) (fp : Footprint) (k : Cont) (stk : List C.Frame) :
    C.Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "z" 4) k actV stk m0) none
        (.stmt .null k (actV.bind "z" 1) stk (m0.alloc 1 16 (vTy LV actV m0 lvZ) (.object true) .unit false).1) ∧
      (∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 8 (SemTests.sz 0) [SemTests.sz 3]] (.ret none)
        (SemTests.act fnNM Temps.init) [] m0) none
        (.run [] (.ret none) a' [] (allocDyn m0 0 (.object true) (tbV.declTy 0 (tXY 3 0))).1)) ∧
      (allocDyn m0 0 (.object true) (tbV.declTy 0 (tXY 3 0))).1 =
        (m0.alloc 1 16 (vTy LV actV m0 lvZ) (.object true) .unit false).1 ∧
      ((allocDyn m0 0 (.object true) (tbV.declTy 0 (tXY 3 0))).1.blocks 1).map (·.size) = some 1 :=
  ⟨.vlaAllocV (lv := lvZ) rfl vla_size_empty (placeable m0 1 16 _ rfl spread_m0 (by decide) (by decide) (by decide)),
    ⟨_, .dynAlloc (sz := 0) (d := { id := 8, type := tN0 }) rfl rfl rfl rfl
      (placeable _ _ 16 _ rfl spread_m0 (by decide) (by decide) (by decide))⟩,
    rfl, rfl⟩

/-- **A size that is not the instance's is undefined in the IR**: 24
bytes with the dimensions `[2, 2]` (`int[2][2]`, 16 bytes), with the
one dimension `[2]` for a template of two holes, or with a dimension
left over (`[2, 3, 99]`); and 4 bytes for `int[•]` with `[2 ^ 62 + 1]`,
whose exact size `2 ^ 64 + 4` is not 4 (no product modulo `2 ^ 64`;
`dynSnap` fails in each). -/
theorem dyn_shape_mismatch (E : EnvSpec) (m : Mem) :
    Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 7 (SemTests.sz 24) [SemTests.sz 2, SemTests.sz 2]] (.ret none)
      (SemTests.act fnNM Temps.init) [] m) none .wrong ∧
    Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 7 (SemTests.sz 24) [SemTests.sz 2]] (.ret none)
      (SemTests.act fnNM Temps.init) [] m) none .wrong ∧
    Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 7 (SemTests.sz 24) [SemTests.sz 2, SemTests.sz 3, SemTests.sz 99]]
      (.ret none) (SemTests.act fnNM Temps.init) [] m) none .wrong ∧
    Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 9 (SemTests.sz 4) [SemTests.sz (2 ^ 62 + 1)]] (.ret none)
      (SemTests.act fnNM Temps.init) [] m) none .wrong :=
  ⟨.dynAllocUB (d := { id := 7, type := tNM }) rfl (fun ⟨_, _, _, h1, h2, h3, _⟩ => by cases h1; cases h2; cases h3),
   .dynAllocUB (d := { id := 7, type := tNM }) rfl (fun ⟨_, _, _, h1, h2, h3, _⟩ => by cases h1; cases h2; cases h3),
   .dynAllocUB (d := { id := 7, type := tNM }) rfl (fun ⟨_, _, _, h1, h2, h3, _⟩ => by cases h1; cases h2; cases h3),
   .dynAllocUB (d := { id := 9, type := tN1 }) rfl (fun ⟨_, _, _, h1, h2, h3, _⟩ => by cases h1; cases h2; cases h3)⟩

/-! ### A bound behind a pointer, a dimension temporary -/

open VerifiedCC.C.SemTestsVla (pvTy lvP actP mP spread_mP pv_ty) in
/-- `int (*[•])[•]`, the template of `p`, slot 11, in a function of its own. -/
def fnP : Func :=
  { SemTests.fn SemTests.intSig [(0, SemTests.blkRet none)] with tables := tbV, dyns := [{ id := 11, type := pvTy }] }

/-- A size temporary holding 5, the second dimension. -/
def tD : Temp .size := ⟨0⟩
def ρ5 : Temps := Temps.init.set ⟨.size, tD⟩ (.int 5)

open VerifiedCC.C.SemTestsVla (pvTy lvP actP mP spread_mP pv_ty) in
/-- **`int (*p[m])[n]` with `m = 3`, `n = 5`**: the IR's dimensions
`[3, t]`, `t` a temporary holding 5, fill the outer length and the one
behind the pointer; the block is C's (`vla_alloc_ptr_rows`), of 24
bytes and the declared type `int (*[3])[5]`. -/
theorem dyn_ptr_rows (E : EnvSpec) (log : List C.Event) (fp : Footprint) (k : Cont) (stk : List C.Frame) :
    C.Step LV E log (.expr (.val (.int 24) fp) (.vlaAlloc "p" 8) k actP stk mP) none
        (.stmt .null k (actP.bind "p" 2) stk (mP.alloc 24 16 (vTy LV actP mP lvP) (.object true) .unit false).1) ∧
      (∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 11 (SemTests.sz 24) [SemTests.sz 3, .temp tD]] (.ret none)
        (SemTests.act fnP ρ5) [] mP) none
        (.run [] (.ret none) a' [] (allocDyn mP 24 (.object true)
          (tbV.declTy 0 (.mk (.array (.mk (.pointer (.mk (.array intTy (.fixed 5)) {} none)) {} none) (.fixed 3)) {} none))).1)) ∧
      (allocDyn mP 24 (.object true)
          (tbV.declTy 0 (.mk (.array (.mk (.pointer (.mk (.array intTy (.fixed 5)) {} none)) {} none) (.fixed 3)) {} none))).1 =
        (mP.alloc 24 16 (vTy LV actP mP lvP) (.object true) .unit false).1 :=
  ⟨(C.SemTestsVla.vla_alloc_ptr_rows log E fp k stk).1,
    ⟨_, .dynAlloc (sz := 24) (d := { id := 11, type := pvTy }) rfl rfl rfl rfl
      (placeable _ _ 16 _ rfl spread_mP (by decide) (by decide) (by decide))⟩,
    by rw [pv_ty]; rfl⟩

/-! ### A table-dependent element in unit 1 -/

/-- `union u s[n]`, entry 0 of unit 1's table (`guComp`, 4 bytes). -/
def uArrTy : QualType := .mk (.array (.mk (.composite 0) {} none) (.variable bnd)) {} none
def lvS : LocalVar := { name := "s", type := uArrTy, align := 4, loc := default }
def vbS : FunctionBody := { vb with locals := vb.locals.push lvS }

/-- Two units, the second's table holding the union. -/
def LS : C.Linked :=
  { LV with units := [C.SemTestsVla.unitV #[], { C.SemTestsVla.unitV #[] with composites := #[C.SemTestsCharMember.guComp] }] }

/-- An activation of unit 1, the bound in block 0. -/
def actS : C.Act := { actV with unit := 1, fn := mainFd vbS, body := vbS }

/-- Unit 1's tables, as the lowering gives its function. -/
def tbS : ObjTables := { target := T, comps := LS.comps 1, enums := LS.enums 1 }

def fnS : Func :=
  { SemTests.fn SemTests.intSig [(0, SemTests.blkRet none)] with tables := tbS, dyns := [{ id := 12, type := uArrTy }] }

/-- `union u[3]`. -/
def uArr3 : QualType := .mk (.array (.mk (.composite 0) {} none) (.fixed 3)) {} none

/-- A size temporary holding 3. -/
def ρ3 : Temps := Temps.init.set ⟨.size, tD⟩ (.int 3)

/-- **`union u s[n]` with `n = 3`, in unit 1**: the union's size (4) and
the declared type are the activation's unit's (`LS.comps 1`): 12 bytes,
`union u[3]` in unit 1's table, the same block in C and in the IR (whose
activation is of unit 1, its function's tables unit 1's). -/
theorem dyn_union_unit1 (E : EnvSpec) (log : List C.Event) (fp : Footprint) (k : Cont) (stk : List C.Frame) :
    C.Step LS E log (.expr (.val (.int 12) fp) (.vlaAlloc "s" 4) k actS stk m0) none
        (.stmt .null k (actS.bind "s" 1) stk (m0.alloc 12 16 (vTy LS actS m0 lvS) (.object true) .unit false).1) ∧
      (∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 12 (SemTests.sz 12) [.temp tD]] (.ret none)
        { SemTests.act fnS ρ3 with unit := 1 } [] m0) none
        (.run [] (.ret none) a' [] (allocDyn m0 12 (.object true) (tbS.declTy 1 uArr3)).1)) ∧
      (allocDyn m0 12 (.object true) (tbS.declTy 1 uArr3)).1 =
        (m0.alloc 12 16 (vTy LS actS m0 lvS) (.object true) .unit false).1 ∧
      tbS.declTy 1 uArr3 = LS.declTy 1 uArr3 :=
  ⟨.vlaAllocV (lv := lvS) rfl (sizeOk_of rfl rfl rfl (by decide))
      (placeable m0 12 16 _ rfl spread_m0 (by decide) (by decide) (by decide)),
    ⟨_, .dynAlloc (sz := 12) (d := { id := 12, type := uArrTy }) rfl rfl rfl rfl
      (placeable _ _ 16 _ rfl spread_m0 (by decide) (by decide) (by decide))⟩,
    rfl, rfl⟩

/-! ### The reserved byte of a `const volatile` zero row -/

open VerifiedCC.C.SemTestsTyped (OCV0 cv0Row cs)

/-- `const volatile int[•][0]`, slot 13, in tables of `SemTestsTyped`'s
composites (`obj`'s). -/
def tbC : ObjTables := { target := T, comps := cs }
def cv0N : QualType := .mk (.array cv0Row (.variable bnd)) {} none
def fnCV : Func :=
  { SemTests.fn SemTests.intSig [(0, SemTests.blkRet none)] with tables := tbC, dyns := [{ id := 13, type := cv0N }] }

open VerifiedCC.C VerifiedCC.C.SemTestsTyped in
/-- Every bit `k` of the reserved byte of `const volatile int[3][0]`'s
one-byte block is `const` and not volatile (`reserved_byte`'s argument,
for each bit). -/
theorem cv0_bits (k : Nat) (hk : k < 8) :
    (blkT (.declared OCV0) 1).ConstAt 0 k ∧ ¬ (blkT (.declared OCV0) 1).VolatileAt 0 k := by
  have hs : OCV0.size OCV0.type.ty = some 0 := by decide +kernel
  have hl : Leaf .empty OCV0 1 0 k [] 0 (reprTy { const := true }) { const := true } := Leaf.tail hs (by decide) hk
  have hq : ∀ {j k p o t q}, Leaf .empty OCV0 1 j k p o t q → t = reprTy { const := true } ∧ q = { const := true } := by
    intro j k p o t q h
    cases h with
    | scalar hsub _ ha => rcases sub_cv0 hsub with e | e <;> subst e <;> exact (ha _ _ rfl).elim
    | bitField hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | pad hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | unionRepr hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | tail => exact ⟨rfl, rfl⟩
  exact ⟨⟨by decide, ⟨_, _, _, _, hl⟩, fun _ _ _ _ h => by rw [(hq h).2]⟩,
    fun h => absurd (h.2.2 _ _ _ _ hl) (by decide)⟩

/-- **`const volatile int a[n][0]` with `n = 3`** (a GNU zero-length
row): the IR's block is one byte (`vlaBytes 0`) of the declared type
`const volatile int[3][0]`, and that reserved byte is `const` and not
volatile (`Leaf.tail` keeps only `const`): each of its 8 bits `const`,
none volatile. -/
theorem dyn_cv_zero_row (E : EnvSpec) :
    (∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 13 (SemTests.sz 0) [SemTests.sz 3]] (.ret none)
        (SemTests.act fnCV Temps.init) [] Mem.empty) none
        (.run [] (.ret none) a' [] (allocDyn Mem.empty 0 (.object true) (tbC.declTy 0 OCV0.type)).1)) ∧
      ∃ blk, (allocDyn Mem.empty 0 (.object true) (tbC.declTy 0 OCV0.type)).1.blocks 0 = some blk ∧
        blk.size = 1 ∧ ∀ k, k < 8 → blk.ConstAt 0 k ∧ ¬ blk.VolatileAt 0 k :=
  ⟨⟨_, .dynAlloc (sz := 0) (d := { id := 13, type := cv0N }) rfl rfl rfl rfl
      ⟨_, SemTests.allocDyn_consistent 0 _ (by decide)⟩⟩,
    _, rfl, rfl, fun k hk => cv0_bits k hk⟩

/-! ### Holes below a fixed length, in an atomic type, in a return type -/

/-- `int[2][•]`, `int (*)[•]` and its instance `int (*)[5]`. -/
def tFix : QualType := .mk (.array (.mk (.array intTy (.variable bnd)) {} none) (.fixed 2)) {} none
def pN (l : LeanCFrontend.Ast.ArrayLen) : QualType := .mk (.pointer (.mk (.array intTy l) {} none)) {} none
/-- `_Atomic(P)[n]` and `P (*[n])(void)`, `P` the pointer `pN l`. -/
def tAt (n m : LeanCFrontend.Ast.ArrayLen) : QualType := .mk (.array (.mk (.atomic (pN m).ty 8 8) {} none) n) {} none
def tFn (n m : LeanCFrontend.Ast.ArrayLen) : QualType :=
  .mk (.array (.mk (.pointer (.mk (.function (.mk (pN m) [] false true)) {} none)) {} none) n) {} none

def tAtN : QualType := tAt (.variable bnd) (.variable bnd₂)
def tFnN : QualType := tFn (.variable bnd) (.variable bnd₂)

def fnH : Func :=
  { SemTests.fn SemTests.intSig [(0, SemTests.blkRet none)] with
    tables := tbV, dyns := [{ id := 14, type := tFix }, { id := 15, type := tAtN }, { id := 16, type := tFnN }] }

/-- **A hole below a fixed outer length**: `int a[2][n]` with `[3]` is
`int[2][3]` (C17 6.7.6.2p2). -/
theorem dyn_fixed_outer (E : EnvSpec) :
    ∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 14 (SemTests.sz 24) [SemTests.sz 3]] (.ret none)
        (SemTests.act fnH Temps.init) [] Mem.empty) none
        (.run [] (.ret none) a' [] (allocDyn Mem.empty 24 (.object true) (tbV.declTy 0 (tXY 2 3))).1) :=
  ⟨_, .dynAlloc (sz := 24) (d := { id := 14, type := tFix }) rfl rfl rfl rfl ⟨_, SemTests.allocDyn_consistent 24 _ (by decide)⟩⟩

/-- **A hole inside an atomic type**: `_Atomic(P) a[n]` for `typedef int
(*P)[m]` with `[2, 5]` is `_Atomic(int (*)[5])[2]`, 16 bytes (C17
6.7.2.4p3). -/
theorem dyn_atomic_ptr (E : EnvSpec) :
    ∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 15 (SemTests.sz 16) [SemTests.sz 2, SemTests.sz 5]] (.ret none)
        (SemTests.act fnH Temps.init) [] Mem.empty) none
        (.run [] (.ret none) a' [] (allocDyn Mem.empty 16 (.object true) (tbV.declTy 0 (tAt (.fixed 2) (.fixed 5)))).1) :=
  ⟨_, .dynAlloc (sz := 16) (d := { id := 15, type := tAtN }) rfl rfl rfl rfl
    ⟨_, SemTests.allocDyn_consistent 16 _ (by decide)⟩⟩

/-- **A hole in a function's return type**: `P (*a[n])(void)` with `[2,
5]` is `int (*(*[2])(void))[5]`, 16 bytes (C17 6.7.6.3p1). -/
theorem dyn_fn_ret (E : EnvSpec) :
    ∃ a', Cfg.Step SemTests.R [] E [] (.run [.dynAlloc 16 (SemTests.sz 16) [SemTests.sz 2, SemTests.sz 5]] (.ret none)
        (SemTests.act fnH Temps.init) [] Mem.empty) none
        (.run [] (.ret none) a' [] (allocDyn Mem.empty 16 (.object true) (tbV.declTy 0 (tFn (.fixed 2) (.fixed 5)))).1) :=
  ⟨_, .dynAlloc (sz := 16) (d := { id := 16, type := tFnN }) rfl rfl rfl rfl
    ⟨_, SemTests.allocDyn_consistent 16 _ (by decide)⟩⟩

/-- **A negative dimension does not instantiate**: the byte template with
`[-1]` at the canonical size 0 has no snapshot (`dynInstLens`'s `0 ≤
d`, which `Int.toNat` would otherwise turn into 0), where `[0]` has
`unsigned char[0]`. -/
theorem dyn_negative_dim :
    dynSnap ({} : ObjTables) DynDecl.bytes [-1] 0 = none ∧
      dynSnap ({} : ObjTables) DynDecl.bytes [0] 0 = some (DynDecl.bytesOf 0) := by
  decide

end VerifiedCC.IR.Cfg.DynTyTests
