/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsAtomics
import VerifiedCC.C.SemTestsVolBits

/-!
# Tests of the C semantics: atomic accesses that hit volatile bits (docs/design/ATOMICS.md, A5-1c)

An atomic operation through a non-volatile `_Atomic` lvalue whose access
hits a bit of an object defined `volatile`, as the block's marks record
it (`AtomicAcc.VolHit`, `Mem.VolHitAt`), is a volatile atomic access with
one event (`AtomicVolStep.hitLoad` and the other `hit` rules, with `HitEv`'s event,
docs/C-SEMANTICS.md, *Atomics*, *Hits*). Over the volatile tests' 8-byte
object (`SemTestsVolatile.mem`, block 0 revealed at 16) declared
`volatile _Atomic int[2]` (`SemTestsAtomics.vaI2`), reached through a
plain `_Atomic int` lvalue, as through a cast pointer:

* `hit_load`, `hit_load_not_silent`: a load is one volatile read event
  and has no silent step (`Step.atomic` excludes the hit);
* `hit_store`: a store is one volatile write event;
* `hit_exchange`: an exchange is one `volRMW` event;
* `raw_bit_hit`, `raw_bit_load`: in `struct { unsigned f : 3; volatile
  unsigned g : 3; }` only bits 3 to 5 are volatile, and a 4-byte access
  hits, as no check of bit 0 alone would find;
* `hit_fetch_add_max_steps`: `atomic_fetch_add` on `INT_MAX` wraps, one
  `volRMW` event with the old and the new value;
* `hit_compound_max_no_step`, `hit_compound_max_ub`: `x += 1` on
  `INT_MAX` has no step (6.5p5), so it is undefined (`Step.atomicUB`):
  the value read is the object's modelled bytes, not the environment's;
* `hit_store_undef_ub`, `weak_cas_undef_fail_event`, `weak_cas_undef_ub`,
  `strong_cas_pick_undef_ub`: an outcome whose value has no ABI value has
  no event and is undefined (`Step.atomicHitUB`), judged per outcome: a
  weak compare-exchange storing `.undef` is undefined though its spurious
  failure has its event, and so is a strong one whose pick of the
  object's indeterminate bytes equals `*expected`;
* `straddle_hit`, `straddle_load`: an 8-byte access of `struct { int a;
  volatile int v; }` that reaches `v`'s bytes is one event of its whole
  width, while its first four bytes alone hit nothing;
* `hit_cas_ok`, `hit_cas_fail`: a compare-exchange that succeeds is one
  `volRMW` with the value read and `desired`; one that fails is one
  `volRMW` with the value read as both (C17 6.7.3p8: implementation-defined;
  a locked `cmpxchg` writes back), and `*expected`'s accesses make no event;
* `union_no_hit`, `union_store_silent`: in `union { volatile int v;
  _Atomic int a; }` no bit is volatile (`a` covers each), so an atomic
  store to it is silent.
-/

namespace VerifiedCC.C.SemTestsAtomicHit

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (actA intTy)
open VerifiedCC.C.SemTestsAtomics (aIntTy lv vE vaI2 addOp fetchAddOp conv_int intMax noHit_of_volFree loadV_det)
open VerifiedCC.C.SemTestsOverflow (noConflict_nil_right noConflict_first)

abbrev LV : Linked := SemTestsVolatile.L
abbrev T : Target := Target.x86_64_linux

def voidQ : QualType := .mk .void {} none

/-- The volatile tests' block 0, of 8 bytes `c` and declared type `ty`. -/
abbrev VM (c : Nat → AByte) (ty : DeclTy) : Mem := SemTestsVolatile.mem 8 c ty

/-- Bytes 4 to 8 of `volatile _Atomic int[2]` are volatile. -/
theorem hit4 : (VM SemTestsVolatile.seven vaI2).VolHitAt 0 4 4 :=
  ⟨_, rfl, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩

/-! ### A load and a store -/

def hload : RExpr := .op (.atomicLoad (lv aIntTy) .seqCst false) intTy [.loc (.blk 0 4 .whole) []]

/-- **An atomic load through a non-volatile lvalue of a volatile object
is a volatile read** (`AtomicVolStep.hitLoad`, `HitEv.load`): one event, the address
20 (16 plus 4) and the value 7. -/
theorem hit_load :
    AtomicVolStep LV actA hload (VM SemTestsVolatile.seven vaI2) (.vol false 20 (.mk 32 7)) (.val (.int 7) [])
      (VM SemTestsVolatile.seven vaI2) :=
  .hitLoad (.load rfl rfl (.ofLoad (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl SemTestsVolatile.decode7) (by simp)))
    hit4 (.load rfl (.known rfl rfl rfl) (.int rfl))

/-- **It has no silent step** (`Step.atomic` asks `¬ AtomicAcc.VolHit`). -/
theorem hit_load_not_silent (E : EnvSpec) (log : List Event) (k : Cont) (e' : RExpr) (m' : Mem) :
    ¬ Step LV E log (.expr hload .discard k actA [] (VM SemTestsVolatile.seven vaI2)) none (.expr e' .discard k actA [] m') := by
  intro h
  obtain ⟨k', hk', h⟩ : ∃ k', k' = k ∧ Step LV E log (.expr hload .discard k actA [] (VM SemTestsVolatile.seven vaI2))
      none (.expr e' .discard k' actA [] m') := ⟨k, rfl, h⟩
  cases h with
  | alloca _ _ _ hp _ =>
    cases hp with
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, hm⟩
      all_goals first | (cases hm; done) | (cases hp'; done)
  | atomic _ hp _ ha _ hh =>
    cases hp with
    | here =>
      cases ha with
      | load _ hacc hl =>
        rw [show atomicAccessOf LV.target (LV.enums actA.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
        cases hacc
        have hl' : Mem.LoadV _ _ _ _ _ _ _ _ := hl
        obtain ⟨_, _, h1⟩ := hl'.toLoad
        cases h1 with
        | mk hr _ _ => cases hr; exact hh hit4
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, h⟩
      · cases hp'; cases ha
      · cases h
  | exprStep _ hp hr =>
    unfold PlugRed at hp
    split at hp
    all_goals
      cases hp with
      | here => cases hr <;> simp_all [storeLhs, liftThrough]
      | kid hk hp' =>
        rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, h⟩
        · cases hp'; cases hr
        · cases h
  | call _ hc => cases hc

/-- **An atomic store through a non-volatile lvalue of a volatile object
is a volatile write** (`HitEv.store`), with the stored value. -/
theorem hit_store :
    ∃ m', AtomicVolStep LV actA
      (.op (.atomicStore (lv aIntTy) vE .seqCst false) voidQ [.loc (.blk 0 4 .whole) [], .val (.int 5) []])
      (VM SemTestsVolatile.seven vaI2) (.vol true 20 (.mk 32 5)) (.val .void []) m' :=
  ⟨_, .hitStore
    (.store (f₁ := []) (f₂ := []) (c := .int 4 true) (al := 4) rfl rfl (noConflict_nil_right _)
      (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl))
    hit4 (.store (base := 16) rfl (.known rfl rfl rfl) (.int rfl))⟩

def xchH : RExpr :=
  .op (.atomicExchange (lv aIntTy) vE .seqCst false) intTy [.loc (.blk 0 4 .whole) [], .val (.int 9) []]

/-- **An atomic exchange of it is one read-modify-write event**
(`HitEv.exchange`): 7 read, 9 written, at 20. -/
theorem hit_exchange :
    ∃ m', AtomicVolStep LV actA xchH (VM SemTestsVolatile.seven vaI2) (.volRMW 20 (.mk 32 7) (.mk 32 9))
      (.val (.int 7) []) m' :=
  ⟨_, .hitExchange (.exchange (c := .int 4 true) (al := 4) (f₁ := []) (f₂ := []) rfl (noConflict_nil_right _)
    ⟨.ofLoad (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl SemTestsVolatile.decode7) (by simp),
      .mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl⟩)
    hit4 (.exchange rfl (.known rfl rfl rfl) (.int rfl) (.int rfl))⟩

/-! ### A volatile bit above bit 0 -/

/-- `struct B { unsigned f : 3; volatile unsigned g : 3; }`
(`SemTestsVolBits.comps`, 1): of its bytes only bits 3 to 5 of byte 0,
`g`'s, are volatile. -/
def bTy : DeclTy :=
  .declared { target := T, unit := 0, comps := SemTestsVolBits.comps, enums := #[], type := SemTestsVolBits.compT 1 }

abbrev BM : Mem := SemTestsVolatile.mem 4 SemTestsVolatile.zeros bTy

/-- **A 4-byte access of it hits** (`Mem.VolHitAt` asks any bit of the
bytes, mask 255), though no byte's bit 0 is volatile: a check of bit 0
alone (mask 1) finds nothing. -/
theorem raw_bit_hit :
    BM.VolHitAt 0 0 4 ∧ ¬ ∃ blk, BM.blocks 0 = some blk ∧ blk.VolBits 0 4 (fun _ => 1) := by
  refine ⟨⟨_, rfl, Block.volBits_of_volAtB 0 3 (by decide) (by decide) (by decide) (by decide +kernel)⟩, ?_⟩
  rintro ⟨_, hb, hv⟩
  simp only [SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
  exact Block.not_volBits_of_noVolBitsB (by decide +kernel) hv

theorem resolveB : BM.Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by simp [SemTestsVolatile.blk]) (SemTestsVolatile.aligned0 rfl rfl (by decide))

/-- **So an atomic load of it through `_Atomic int` is one volatile read**
of its 4 bytes, at 16. -/
theorem raw_bit_load :
    AtomicVolStep LV actA (.op (.atomicLoad (lv aIntTy) .seqCst false) intTy [.loc (.blk 0 0 .whole) []]) BM
      (.vol false 16 (.mk 32 0)) (.val (.int 0) []) BM :=
  .hitLoad (.load rfl rfl (.ofLoad (.mk resolveB rfl (.int (SemTestsVolatile.exposeInts _ [0, 0, 0, 0]) rfl)) (by simp)))
    raw_bit_hit.1 (.load rfl (.known rfl rfl rfl) (.int rfl))

/-! ### Read-modify-writes on `INT_MAX` -/

/-- `INT_MAX` at bytes 4 to 8. -/
def maxC : Nat → AByte := fun i => if 4 ≤ i ∧ i < 8 then .int ((bytesOfInt 4 2147483647).getD (i - 4) 0) else .int 0

theorem maxHit : (VM maxC vaI2).VolHitAt 0 4 4 :=
  ⟨_, rfl, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩

theorem max_bytes {ty : DeclTy} :
    Mem.getBytes (SemTestsVolatile.blk 8 maxC ty) 4 (Chunk.int 4 true).size = (bytesOfInt 4 2147483647).map .int := rfl

theorem load_max {ty : DeclTy} :
    (VM maxC ty).Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4 (VM maxC ty) (.int (intOfBytes true (bytesOfInt 4 2147483647))) :=
  .mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl (by rw [max_bytes]; exact .int (SemTestsVolatile.exposeInts _ _) rfl)

def rmwH (op : AtomicRMWOp) (old : Bool) (y : Int) : RExpr :=
  .op (.atomicRMW op (lv aIntTy) vE old .seqCst) intTy [.loc (.blk 0 4 .whole) [], .val (.int y) []]

/-- **`atomic_fetch_add` on a volatile `INT_MAX` steps and wraps**
(7.17.7.5p3 gives signed types two's complement wrapping; the frontend
lowers it to `unsigned int` arithmetic): one read-modify-write event,
`INT_MAX` read and `INT_MIN` written (`HitEv.rmw`). -/
theorem hit_fetch_add_max_steps :
    ∃ m', AtomicVolStep LV actA (rmwH fetchAddOp true 1) (VM maxC vaI2)
      (.volRMW 20 (.mk 32 (BitVec.ofInt 32 2147483647)) (.mk 32 (BitVec.ofInt 32 (-2147483648))))
      (.val (.int 2147483647) []) m' := by
  have hs := AtomicStep.rmw (X := ⟨LV, actA⟩) (op := fetchAddOp) (obj := lv aIntTy) (val := vE) (old := true)
    (o := .seqCst) (ty := intTy) (f₁ := []) (y := .int 1) (z := .int (convInt T .int 2147483648)) rfl
    (noConflict_nil_right _)
    (.arith (conv_int (.inr (.inr (.inr (.inr rfl)))) .int .uint _) rfl (by rw [intMax]; rfl)
      (conv_int (.inr (.inr (.inr (.inl rfl)))) .uint .int 2147483648))
    (m := VM maxC vaI2) ⟨.ofLoad (load_max (ty := vaI2)) (by simp), .mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl⟩
  rw [intMax, show convInt T .int 2147483648 = -2147483648 from by decide] at hs
  exact ⟨_, .hitRMW hs maxHit (.rmw (.known rfl rfl rfl) (.int rfl) (.int rfl))⟩

/-- **`x += 1` on a volatile `INT_MAX` through an `_Atomic int` lvalue
has no step** (6.5p5, 6.5.16.2p3): the value read is the object's
modelled bytes (docs/C-SEMANTICS.md, *Volatile accesses*), here
`INT_MAX`, and the sum overflows, as without the hit. -/
theorem hit_compound_max_no_step :
    ¬ ∃ acc r m', AtomicStep ⟨LV, actA⟩ (rmwH addOp false 1) (VM maxC vaI2) acc r m' := by
  have hbytes : ∀ m : Mem, Mem.intBytes m (Mem.getBytes (SemTestsVolatile.blk 8 maxC vaI2) 4 (Chunk.int 4 true).size) =
      some (bytesOfInt 4 2147483647) := fun _ => rfl
  rintro ⟨_, _, _, h⟩
  cases h with
  | rmw hacc _ hn hm =>
    rw [show atomicAccessNV LV.target (LV.enums actA.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨hl, -⟩ := hm
    replace hl := loadV_det hl load_max
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [SemTestsVolatile.mem] at hb; subst hb
        cases hd with
        | int he hi =>
          rw [hbytes] at hi; cases hi
          cases hn with
          | arith hc₁ hk har _ =>
            cases hc₁ with
            | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
            | int _ _ hdst =>
              cases hdst
              simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
              rw [intMax] at har
              have : intArith .add true 32 (convInt LV.target .int 2147483647) 1 = none := by decide
              rw [this] at har; cases har
            | intToFlt _ _ _ hd => cases hd
            | fltToInt _ hs => cases hs
            | fltToFlt _ hs => cases hs
            | wideToFlt _ _ _ hd => cases hd
            | fltToWide _ hs => cases hs
            | intToCplx _ _ _ h | wideToCplx _ _ _ h | fltToCplx _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
          | farith hk => cases hk
        | indet _ _ _ hi => rw [hbytes] at hi; cases hi

/-- **So it is undefined** (`Step.atomicUB`), not a volatile access the
environment could make defined. -/
theorem hit_compound_max_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LV E log (.expr (rmwH addOp false 1) .discard k actA [] (VM maxC vaI2)) none .wrong :=
  .atomicUB (r' := .hole []) (e' := .hole []) .here
    ⟨by simp [RExpr.done], ⟨rfl, by simp [AtomicRMWOpIn, addOp, arithIntOf]⟩⟩ (fun h => by cases h) .refl
    hit_compound_max_no_step rfl

/-! ### Compare-exchanges -/

/-- Block 0 the volatile object (7 at offset 4), block 1 the plain `int`
`e` holding `e`, for `*expected`. -/
def CM (e : Int) : Mem :=
  { VM SemTestsVolatile.seven vaI2 with
    blocks := fun b => if b = 0 then some (SemTestsVolatile.blk 8 SemTestsVolatile.seven vaI2)
      else if b = 1 then some (SemTestsAtomics.cell e) else none,
    next := 2 }

def casH (d : Int) : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE false .seqCst .relaxed false false) intTy
    [.loc (.blk 0 4 .whole) [], .loc (.blk 1 0 .whole) [], .val (.int d) []]

theorem seven_bytes' {ty : DeclTy} :
    Mem.getBytes (SemTestsVolatile.blk 8 SemTestsVolatile.seven ty) 4 (Chunk.int 4 true).size =
      ([7, 0, 0, 0] : List (BitVec 8)).map .int := rfl

theorem resolveCM (e : Int) : (CM e).Resolve (.blk 0 4 .whole) 4 4 0 4 :=
  .blk rfl rfl rfl (by simp [SemTestsVolatile.blk]) (SemTestsVolatile.aligned0 rfl rfl (by decide))

theorem loadCM (e : Int) : (CM e).Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4 (CM e) (.int 7) :=
  .mk (resolveCM e) rfl (by rw [seven_bytes']; exact .int (SemTestsVolatile.exposeInts _ [7, 0, 0, 0]) rfl)

theorem hitCM (e : Int) : (CM e).VolHitAt 0 4 4 :=
  ⟨_, rfl, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩

/-- **A successful compare-exchange of a volatile object through an
`_Atomic int` lvalue is one read-modify-write event** (`HitEv.casOk`): 7
read, `desired` 9 written; `*expected`'s read makes none. -/
theorem hit_cas_ok :
    ∃ m', AtomicVolStep LV actA (casH 9) (CM 7) (.volRMW 20 (.mk 32 7) (.mk 32 9)) (.val (.int 1) []) m' := by
  have hs := AtomicStep.casOk (X := ⟨LV, actA⟩) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false)
    (so := .seqCst) (fo := .relaxed) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .int 9) (m := CM 7)
    rfl rfl rfl rfl (noConflict_first []) (SemTestsAtomics.loadE 0 7 0 (CM 7) rfl)
    (by rw [SemTestsAtomics.int7]; exact SemTestsAtomics.same_int _ 7)
    ⟨.ofLoad (loadCM 7) (by simp), .mk (resolveCM 7) rfl (by writable_bytes) rfl⟩
  exact ⟨_, .hitCas hs (hitCM 7) (.casOk (.known rfl rfl rfl) (.int rfl) (.int rfl))⟩

/-- **A failed one is one read-modify-write event that writes back the
value read** (`HitEv.casFail`, D2): 7 read, and 7 as the value written,
though `desired` is 9; the copy into `*expected` (3 there) makes none. -/
theorem hit_cas_fail :
    ∃ m', AtomicVolStep LV actA (casH 9) (CM 3) (.volRMW 20 (.mk 32 7) (.mk 32 7)) (.val (.int 0) []) m' := by
  have hs := AtomicStep.casFail (X := ⟨LV, actA⟩) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false)
    (wb := false) (so := .seqCst) (fo := .relaxed) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .int 9)
    (m := CM 3) rfl rfl rfl rfl (noConflict_first []) (.ofLoad (loadCM 3) (by simp)) ⟨_, rfl, by writable_bytes⟩
    (SemTestsAtomics.loadE 0 3 0 (CM 3) rfl)
    (by rw [show intOfBytes true (bytesOfInt 4 3) = 3 by decide]; exact SemTestsAtomics.same_int_ne _ (by decide))
    (.inl rfl) (fun h => by cases h)
    ⟨_, _, rfl, rfl, Block.writableBytes_of_constFree rfl (by decide +kernel) _ _, rfl⟩
  exact ⟨_, .hitCas hs (hitCM 3) (.casFail (.known rfl rfl rfl) (.int rfl))⟩

/-! ### Outcomes with no event -/

def ustore : RExpr :=
  .op (.atomicStore (lv aIntTy) vE .seqCst false) voidQ [.loc (.blk 0 4 .whole) [], .val .undef []]

/-- **A hit store of an indeterminate value is undefined**
(`Step.atomicHitUB`): the store has an `AtomicStep`, but `.undef` has no
ABI value, so no event (`HitEv`). -/
theorem hit_store_undef_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LV E log (.expr ustore .discard k actA [] (VM SemTestsVolatile.seven vaI2)) none .wrong :=
  .atomicHitUB (r' := .hole []) (e' := .hole []) .here ⟨by simp [ustore, RExpr.done], rfl⟩ (fun h => by cases h) .refl
    (.store (f₁ := []) (f₂ := []) (c := .int 4 true) (al := 4) rfl rfl (noConflict_nil_right _)
      (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl))
    hit4 (by rintro ⟨_, _, he⟩; cases he with | store _ _ hv => cases hv) rfl

/-- A compare-exchange of the volatile object (`CM`), `weak` or strong,
with `desired` the value `d`. -/
def casW (weak : Bool) (d : Val) : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE weak .seqCst .relaxed false false) intTy
    [.loc (.blk 0 4 .whole) [], .loc (.blk 1 0 .whole) [], .val d []]

/-- The weak compare-exchange of 7 against 7 succeeds, storing `.undef`. -/
theorem casW_ok_step :
    ∃ r' m', AtomicStep ⟨LV, actA⟩ (casW true .undef) (CM 7) (.casOk .seqCst 0 4 4 (.int 7) .undef 1 0 (.int 7)) r' m' :=
  ⟨_, _, AtomicStep.casOk (X := ⟨LV, actA⟩) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := true)
    (so := .seqCst) (fo := .relaxed) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .undef) (m := CM 7)
    rfl rfl rfl rfl (noConflict_first []) (SemTestsAtomics.int7 ▸ SemTestsAtomics.loadE 0 7 0 (CM 7) rfl)
    (SemTestsAtomics.same_int _ 7)
    ⟨.ofLoad (loadCM 7) (by simp), .mk (resolveCM 7) rfl (by writable_bytes) rfl⟩⟩

/-- **Its spurious failure has its event** (7.17.7.4p5: a weak
compare-exchange may fail although the values are the same): 7 read and
written back. -/
theorem weak_cas_undef_fail_event :
    ∃ m', AtomicVolStep LV actA (casW true .undef) (CM 7) (.volRMW 20 (.mk 32 7) (.mk 32 7)) (.val (.int 0) []) m' := by
  have hs := AtomicStep.casFail (X := ⟨LV, actA⟩) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := true)
    (wb := false) (so := .seqCst) (fo := .relaxed) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .undef)
    (m := CM 7) rfl rfl rfl rfl (noConflict_first []) (.ofLoad (loadCM 7) (by simp)) ⟨_, rfl, by writable_bytes⟩
    (SemTestsAtomics.int7 ▸ SemTestsAtomics.loadE 0 7 0 (CM 7) rfl) (SemTestsAtomics.same_int _ 7)
    (.inr rfl) (fun h => by cases h)
    ⟨_, _, rfl, rfl, Block.writableBytes_of_constFree rfl (by decide +kernel) _ _, rfl⟩
  exact ⟨_, .hitCas hs (hitCM 7) (.casFail (.known rfl rfl rfl) (.int rfl))⟩

/-- **But its success, which stores `.undef`, has no event, so the
operation is undefined** (`Step.atomicHitUB`, judged per outcome): the
failure's event does not make the success defined. -/
theorem weak_cas_undef_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LV E log (.expr (casW true .undef) .discard k actA [] (CM 7)) none .wrong := by
  obtain ⟨_, _, hs⟩ := casW_ok_step
  exact .atomicHitUB (r' := .hole []) (e' := .hole []) .here
    ⟨by simp [casW, RExpr.done], ⟨_, _, _, rfl, rfl, rfl⟩⟩ (fun h => by cases h) .refl hs (hitCM 7)
    (by rintro ⟨_, _, he⟩; cases he with | casOk _ _ h₂ => cases h₂) rfl

/-- Bytes 4 to 8 never written (`.undef`), the rest 0. -/
def UC : Nat → AByte := fun i => if 4 ≤ i ∧ i < 8 then .undef else .int 0

/-- Block 0 the volatile object with `UC`'s bytes, block 1 `*expected`
holding 7. -/
def CU : Mem :=
  { VM UC vaI2 with
    blocks := fun b => if b = 0 then some (SemTestsVolatile.blk 8 UC vaI2)
      else if b = 1 then some (SemTestsAtomics.cell 7) else none,
    next := 2 }

/-- The object's block with its bytes picked as `xs`. -/
def B0p (xs : List (BitVec 8)) : Block :=
  Mem.setBytes (SemTestsVolatile.blk 8 UC vaI2) 4 (Mem.fillUndef (Mem.getBytes (SemTestsVolatile.blk 8 UC vaI2) 4 4) xs)

/-- `CU` with the object's bytes picked as `xs`. -/
def CUp (xs : List (BitVec 8)) : Mem := CU.update 0 (B0p xs)

theorem CUp_b0 (xs : List (BitVec 8)) : (CUp xs).blocks 0 = some (B0p xs) := by simp [CUp, Mem.update]

theorem resolveCU : CU.Resolve (.blk 0 4 .whole) 4 4 0 4 :=
  .blk rfl rfl rfl (by simp [SemTestsVolatile.blk]) (SemTestsVolatile.aligned0 rfl rfl (by decide))

theorem resolveCUp (xs : List (BitVec 8)) : (CUp xs).Resolve (.blk 0 4 .whole) 4 4 0 4 :=
  .blk (CUp_b0 xs) rfl rfl (by simp [B0p, Mem.setBytes, SemTestsVolatile.blk])
    (SemTestsVolatile.aligned0 (CUp_b0 xs) rfl (by decide))

theorem hitCU : CU.VolHitAt 0 4 4 :=
  ⟨_, rfl, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩

/-- **The strong compare-exchange's read picks 7, the value of
`*expected`, so it succeeds, storing `desired`** (`.undef`). -/
theorem casU_ok_step :
    ∃ r' m', AtomicStep ⟨LV, actA⟩ (casW false .undef) CU (.casOk .seqCst 0 4 4 (.int 7) .undef 1 0 (.int 7)) r' m' := by
  have hl : CU.LoadV (.int 4 true) 4 (.blk 0 4 .whole) 0 4 (CUp [7, 0, 0, 0]) (.int 7) :=
    .wide (xs := [7, 0, 0, 0]) rfl
      (.mk resolveCU rfl (.indet (by simp) (by simp)
        (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
          (.other (fun _ _ h => by cases h) .nil))))
        (by simp [Mem.intBytes, Mem.intByte, Mem.getBytes, SemTestsVolatile.blk, UC, Chunk.size,
          show List.range 4 = [0, 1, 2, 3] from rfl])))
      rfl (.mk rfl rfl rfl ⟨0, by simp, by simp [SemTestsVolatile.blk, UC]⟩)
      (.mk (resolveCUp _) (CUp_b0 _)
        (.int (SemTestsVolatile.exposeInts _ [7, 0, 0, 0]) rfl))
  exact ⟨_, _, AtomicStep.casOk (X := ⟨LV, actA⟩) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false)
    (so := .seqCst) (fo := .relaxed) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .undef) (m := CU)
    rfl rfl rfl rfl (noConflict_first []) (SemTestsAtomics.int7 ▸ SemTestsAtomics.loadE 0 7 0 (CUp [7, 0, 0, 0]) rfl)
    (SemTestsAtomics.same_int _ 7)
    ⟨hl, .mk (resolveCUp _) (CUp_b0 _) (by writable_bytes) rfl⟩⟩

/-- **So the strong compare-exchange is undefined** (`Step.atomicHitUB`):
the pick of 7 makes it succeed and store `.undef`, with no event,
whether or not another pick fails with its event. -/
theorem strong_cas_pick_undef_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step LV E log (.expr (casW false .undef) .discard k actA [] CU) none .wrong := by
  obtain ⟨_, _, hs⟩ := casU_ok_step
  exact .atomicHitUB (r' := .hole []) (e' := .hole []) .here
    ⟨by simp [casW, RExpr.done], ⟨_, _, _, rfl, rfl, rfl⟩⟩ (fun h => by cases h) .refl hs hitCU
    (by rintro ⟨_, _, he⟩; cases he with | casOk _ _ h₂ => cases h₂) rfl

/-! ### An access that straddles volatile bytes -/

/-- `_Atomic long`. -/
def aLongTy : QualType := .mk (.atomic (.int .long) 8 8) {} none

def lload : RExpr := .op (.atomicLoad (lv aLongTy) .seqCst false) (.mk (.int .long) {} none) [.loc (.blk 0 0 .whole) []]

/-- **An access reaching one volatile byte among others hits**: the 8
bytes of `struct S { int a; volatile int v; }` (`SemTestsVolatile.sDefTy`)
include `v`'s, but its first four bytes, `a`'s, hit nothing. -/
theorem straddle_hit :
    (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy).VolHitAt 0 0 8 ∧
      ¬ (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy).VolHitAt 0 0 4 := by
  refine ⟨⟨_, rfl, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩, ?_⟩
  rintro ⟨_, hb, hv⟩
  simp only [SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
  exact Block.not_volBits_of_noVolBitsB (by decide +kernel) hv

theorem resolve0_8 : (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy).Resolve (.blk 0 0 .whole) 8 8 0 0 :=
  .blk rfl rfl rfl (by simp [SemTestsVolatile.blk]) (SemTestsVolatile.aligned0 rfl rfl (by decide))

theorem zeros_bytes {ty : DeclTy} :
    Mem.getBytes (SemTestsVolatile.blk 8 SemTestsVolatile.zeros ty) 0 (Chunk.int 8 true).size =
      ([0, 0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int := rfl

theorem straddle_l :
    (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy).Load (.int 8 true) 8 (.blk 0 0 .whole) 0 0
      (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy) (.int 0) :=
  .mk resolve0_8 rfl (by rw [zeros_bytes]; exact .int (SemTestsVolatile.exposeInts _ [0, 0, 0, 0, 0, 0, 0, 0]) rfl)

/-- **So an 8-byte atomic load of it is one volatile read of all 8
bytes** at the object's address, 16. -/
theorem straddle_load :
    AtomicVolStep LV actA lload (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy) (.vol false 16 (.mk 64 0))
      (.val (.int 0) []) (VM SemTestsVolatile.zeros SemTestsVolatile.sDefTy) :=
  .hitLoad (.load rfl rfl (.ofLoad straddle_l (by simp))) straddle_hit.1 (.load rfl (.known rfl rfl rfl) (.int rfl))

/-! ### A union whose bits are not volatile -/

/-- `union { volatile int v; _Atomic int a; }`. -/
def uvaC : Composite :=
  { tag := some "ua", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "v", type := SemTestsVolatile.vintTy, offset := 0, align := 4 },
      { name := some "a", type := aIntTy, offset := 0, align := 4 }] }

def uvaTy : DeclTy :=
  .declared { target := T, unit := 0, comps := #[uvaC], enums := #[], type := .mk (.composite 0) {} none }

abbrev UM : Mem := SemTestsVolatile.mem 4 SemTestsVolatile.zeros uvaTy

/-- **No bit of the union is volatile** (`Block.VolatileAt`: volatile at
every leaf covering it, and `a` covers each), so no access of it hits. -/
theorem union_no_hit : ¬ UM.VolHitAt 0 0 4 := by
  rintro ⟨_, hb, hv⟩
  simp only [SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
  exact Block.not_volBits_of_noVolBitsB (by decide +kernel) hv

theorem resolve0_4 : UM.Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by simp [SemTestsVolatile.blk]) (SemTestsVolatile.aligned0 rfl rfl (by decide))

/-- **`u.a = 5` is a plain atomic store** (`Step.atomic`, silent). -/
theorem union_store_silent (E : EnvSpec) (log : List Event) (k : Cont) :
    ∃ m', Step LV E log
      (.expr (.op (.atomicStore (lv aIntTy) vE .seqCst false) voidQ [.loc (.blk 0 0 .whole) [], .val (.int 5) []])
        .discard k actA [] UM)
      none (.expr (.val .void []) .discard k actA [] m') :=
  ⟨_, .atomic (SemTestsVolatile.noConflict_le1 _ (by decide)) .here (fun h => by cases h)
    (.store (f₁ := []) (f₂ := []) (c := .int 4 true) (al := 4) rfl rfl (noConflict_nil_right _)
      (.mk resolve0_4 rfl (by writable_bytes) rfl)) rfl union_no_hit⟩

end VerifiedCC.C.SemTestsAtomicHit
