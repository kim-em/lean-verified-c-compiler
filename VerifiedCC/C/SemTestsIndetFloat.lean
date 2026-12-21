/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsIndetScalar

/-!
# Regression tests of the C semantics: a floating read of an indeterminate byte

Definitions-only tests that pin a case less defined than C17
(docs/C-SEMANTICS.md, *Bytes and the uninitialised-read rule*,
`c17-147`; issue #574), at a floating type, which the intake admits
for array elements since #869 (and, since #692's S3b, for a floating
member of an addressed structure with no initialiser):

```c
int f(void) {
    double a[2];
    unsigned char *p = (unsigned char *)a;
    for (int i = 1; i < 8; i++) p[i] = 0;
    return a[0] > 0.0;
}
```

binary64 has no non-value representation (docs/design/FLOATS.md, F1),
and `a` is not `register`-like (its element access decays it), so C17
gives the read of `a[0]` an unspecified value (6.2.6.1p5, 3.19.2,
3.19.3), and the comparison is defined. Here the read (chunk `.flt
.f64`), with byte 0 still `.undef`, gives a `mixed` value, and the
comparison has no step.

Block 0 is `a` (16 bytes, 16-aligned as `C.localAlign` makes an
automatic array of 16 bytes: byte 0 `.undef`, bytes 1 to 7 holding
their index in place of the program's zeros, and bytes 8 to 15, `a[1]`,
which the program never writes, arbitrary fixture data that no test
reads). The designation of `a[0]` is
taken as evaluated: the tests start at the load.

* `a0_read_mixed`: the lvalue conversion of `a[0]` gives `mixed` of its
  eight bytes, and nothing else;
* `cmp_mixed_no_step`: `a[0] > 0.0` on that value has no step, where on
  a `double` it has one (`cmp_control`);
* `b0_read_mixed`, `cmp_mixed_no_step_f32` and `cmp_control_f32`: the
  same at `float` (binary32).

When #574 is lifted at the load, `a0_read_mixed` and `b0_read_mixed` fail.
-/

namespace VerifiedCC.C.SemTestsIndetFloat

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy
open VerifiedCC.C.SemTestsIndetScalar (resolve_blk)

/-- `int`. -/
def iQT : QualType := .mk (.int .int) {} none

/-- `double`. -/
def dQT : QualType := .mk (.float .double) {} none

/-- `a`, a `double [2]` whose byte 0 was never written. -/
def aBlk : Block :=
  { size := 16, align := 16, contents := fun j => if j = 0 then .undef else .int (BitVec.ofNat 8 j),
    alive := true, addr := none, exposed := false, born := 0, died := none, kind := .object true, volatile := [],
    owner := .unit, ty := fixTy (fxArr dQT 2) }

/-- The memory before the read. -/
def aMem : Mem :=
  { blocks := fun b => if b = 0 then some aBlk else none,
    next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The bytes of `a[0]`. -/
def a0Bytes : List AByte := [.undef, .int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7]

/-- The value the read of `a[0]` gives. -/
def a0Val : Val := .mixed a0Bytes

/-- A stand-in for `a[0]` as an lvalue: a synthetic designator, named
`a0`, of type `double`, whose evaluation is taken as done (its location,
block 0 at offset 0, is the operand of `loadA0`). The tests pin the load
after the designation and the comparison, not the subscript's
evaluation. -/
def a0L : Ast.Expr := .mk (.var (.local "a0")) dQT .lvalue default

/-- The lvalue conversion of `a[0]`, its designator evaluated. -/
def loadA0 : RExpr := .op (.conv .lvalue a0L false false []) dQT [.loc (.blk 0 0) []]

/-- The touch of the read. -/
def a0Touch : Touch := ⟨false, 0, 0, 8, false, false, lvRepr a0L, touchKind (.flt .f64) a0L⟩

theorem aligned_a0 : Mem.Aligned aMem (.blk 0 0) 8 := aligned_of _ 0 aBlk 0 8 rfl (by decide) (by decide)

theorem a0Bytes_eq : Mem.getBytes aBlk 0 (Chunk.flt .f64).size = a0Bytes := by decide

theorem exposeFrags_a0 (m : Mem) : Mem.ExposeFrags m a0Bytes m := by
  simp only [a0Bytes]
  repeat' first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_

theorem exposeFrags_a0_det {m m' : Mem} (h : Mem.ExposeFrags m a0Bytes m') : m' = m := by
  simp only [a0Bytes] at h
  cases h with | other _ h => cases h with | other _ h => cases h with | other _ h =>
  cases h with | other _ h => cases h with | other _ h => cases h with | other _ h =>
  cases h with | other _ h => cases h with | other _ h => cases h; rfl

/-- The only decoding of `a[0]`'s bytes as `double` is `a0Val`. -/
theorem decode_a0 (m m' : Mem) (v : Val) (h : Mem.Decode m (.flt .f64) a0Bytes m' v) : m' = m ∧ v = a0Val := by
  cases h with
  | flt he hi =>
    obtain rfl := exposeFrags_a0_det he
    simp [a0Bytes, Mem.intBytes, Mem.intByte] at hi
  | indet _ _ he _ =>
    obtain rfl := exposeFrags_a0_det he
    simp [a0Bytes, a0Val, Chunk.isByte, Chunk.size, FFmt.bytes, Mem.intAByte, Mem.intByte]

theorem decode_a0_ok (m : Mem) : Mem.Decode m (.flt .f64) a0Bytes m a0Val := by
  have h := Mem.Decode.indet (c := .flt .f64) (by decide) (by decide) (exposeFrags_a0 m)
    (by simp [a0Bytes, Mem.intBytes, Mem.intByte])
  simpa [a0Bytes, a0Val, Chunk.isByte, Chunk.size, FFmt.bytes, Mem.intAByte, Mem.intByte] using h

/-- **The read of `a[0]`**: the lvalue conversion at `double` (chunk
`.flt .f64`) gives `mixed` of its bytes, and nothing else, where C17
gives an unspecified value. -/
theorem a0_read_mixed :
    Red ctxA loadA0 aMem (.val a0Val [a0Touch]) aMem ∧
      ∀ r m', Red ctxA loadA0 aMem r m' → r = .val a0Val [a0Touch] ∧ m' = aMem := by
  have hl : Mem.Load aMem (.flt .f64) 8 (.blk 0 0) 0 0 aMem a0Val :=
    .mk (blk := aBlk) (.blk rfl rfl rfl (by decide) aligned_a0) rfl
      (by rw [a0Bytes_eq]; exact decode_a0_ok _)
  refine ⟨.load (c := .flt .f64) (al := 8) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (by simp [WriteClash]), ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, dQT, a0L, fltFmt] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    change Mem.Decode aMem (.flt .f64) a0Bytes _ _ at hd
    obtain ⟨rfl, rfl⟩ := decode_a0 _ _ _ hd
    exact ⟨rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- `0.0`, and `1.0`, as binary64. -/
def zero64 : BitVec 64 := 0
def one64 : BitVec 64 := 0x3FF0000000000000

/-- **A use**: `a[0] > 0.0` (6.5.8) on that value has no step, where C17
compares the unspecified value with 0. -/
theorem cmp_mixed_no_step (a b : Ast.Expr) (f₁ f₂ : Footprint) (m : Mem) :
    ¬ ∃ r m', Red ctxA (.op (.cmp .gt .double a b false) iQT [.val a0Val f₁, .val (.f64 zero64) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | cmpFlt _ _ ht => simp [fltCmp, a0Val] at ht
  | _ => first | contradiction | simp_all [a0Val, cplxArithOf, cmpCplxOf, fltFmt]

/-- The control of `cmp_mixed_no_step`: on a `double` (1.0), `a[0] > 0.0`
gives 1. -/
theorem cmp_control (a b : Ast.Expr) (m : Mem) :
    Red ctxA (.op (.cmp .gt .double a b false) iQT [.val (.f64 one64) [], .val (.f64 zero64) []]) m
      (.val (.int 1) []) m := by
  have e : cmpFltOf ctxA.L.target .double = some .f64 := rfl
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  exact .cmpFlt (o := .gt) (t := true) e hnc (by decide +kernel)

/-! ### The same at `float` (binary32)

The bytes of block 0 read as the first element of a `float b[4]` (the
same 16 bytes, 16-aligned, byte 0 `.undef`): `b[0] > 0.0f` has no step
either, against its control. -/

/-- `float`. -/
def fQT : QualType := .mk (.float .float) {} none

/-- The bytes of `b[0]`. -/
def b0Bytes : List AByte := [.undef, .int 1, .int 2, .int 3]

/-- The value the read of `b[0]` gives. -/
def b0Val : Val := .mixed b0Bytes

/-- A stand-in for `b[0]` as an lvalue, as `a0L`: a synthetic designator
of type `float`, its evaluation taken as done. -/
def b0L : Ast.Expr := .mk (.var (.local "b0")) fQT .lvalue default

/-- The lvalue conversion of `b[0]`, its designator evaluated. -/
def loadB0 : RExpr := .op (.conv .lvalue b0L false false []) fQT [.loc (.blk 0 0) []]

/-- The touch of the read. -/
def b0Touch : Touch := ⟨false, 0, 0, 4, false, false, lvRepr b0L, touchKind (.flt .f32) b0L⟩

theorem aligned_b0 : Mem.Aligned aMem (.blk 0 0) 4 := aligned_of _ 0 aBlk 0 4 rfl (by decide) (by decide)

theorem b0Bytes_eq : Mem.getBytes aBlk 0 (Chunk.flt .f32).size = b0Bytes := by decide

theorem exposeFrags_b0 (m : Mem) : Mem.ExposeFrags m b0Bytes m := by
  simp only [b0Bytes]
  repeat' first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_

theorem exposeFrags_b0_det {m m' : Mem} (h : Mem.ExposeFrags m b0Bytes m') : m' = m := by
  simp only [b0Bytes] at h
  cases h with | other _ h => cases h with | other _ h => cases h with | other _ h =>
  cases h with | other _ h => cases h; rfl

/-- The only decoding of `b[0]`'s bytes as `float` is `b0Val`. -/
theorem decode_b0 (m m' : Mem) (v : Val) (h : Mem.Decode m (.flt .f32) b0Bytes m' v) : m' = m ∧ v = b0Val := by
  cases h with
  | flt he hi =>
    obtain rfl := exposeFrags_b0_det he
    simp [b0Bytes, Mem.intBytes, Mem.intByte] at hi
  | indet _ _ he _ =>
    obtain rfl := exposeFrags_b0_det he
    simp [b0Bytes, b0Val, Chunk.isByte, Chunk.size, FFmt.bytes, Mem.intAByte, Mem.intByte]

theorem decode_b0_ok (m : Mem) : Mem.Decode m (.flt .f32) b0Bytes m b0Val := by
  have h := Mem.Decode.indet (c := .flt .f32) (by decide) (by decide) (exposeFrags_b0 m)
    (by simp [b0Bytes, Mem.intBytes, Mem.intByte])
  simpa [b0Bytes, b0Val, Chunk.isByte, Chunk.size, FFmt.bytes, Mem.intAByte, Mem.intByte] using h

/-- **The read of `b[0]`**: the lvalue conversion at `float` (chunk
`.flt .f32`) gives `mixed` of its bytes, and nothing else. -/
theorem b0_read_mixed :
    Red ctxA loadB0 aMem (.val b0Val [b0Touch]) aMem ∧
      ∀ r m', Red ctxA loadB0 aMem r m' → r = .val b0Val [b0Touch] ∧ m' = aMem := by
  have hl : Mem.Load aMem (.flt .f32) 4 (.blk 0 0) 0 0 aMem b0Val :=
    .mk (blk := aBlk) (.blk rfl rfl rfl (by decide) aligned_b0) rfl
      (by rw [b0Bytes_eq]; exact decode_b0_ok _)
  refine ⟨.load (c := .flt .f32) (al := 4) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (by simp [WriteClash]), ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, fQT, b0L, fltFmt] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    change Mem.Decode aMem (.flt .f32) b0Bytes _ _ at hd
    obtain ⟨rfl, rfl⟩ := decode_b0 _ _ _ hd
    exact ⟨rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- `0.0f`, and `1.0f`, as binary32. -/
def zero32 : BitVec 32 := 0
def one32 : BitVec 32 := 0x3F800000

/-- **A use**: `b[0] > 0.0f` on that value has no step. -/
theorem cmp_mixed_no_step_f32 (a b : Ast.Expr) (f₁ f₂ : Footprint) (m : Mem) :
    ¬ ∃ r m', Red ctxA (.op (.cmp .gt .float a b false) iQT [.val b0Val f₁, .val (.f32 zero32) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | cmpFlt _ _ ht => simp [fltCmp, b0Val] at ht
  | _ => first | contradiction | simp_all [b0Val, cplxArithOf, cmpCplxOf, fltFmt]

/-- The control of `cmp_mixed_no_step_f32`: on a `float` (1.0f),
`b[0] > 0.0f` gives 1. -/
theorem cmp_control_f32 (a b : Ast.Expr) (m : Mem) :
    Red ctxA (.op (.cmp .gt .float a b false) iQT [.val (.f32 one32) [], .val (.f32 zero32) []]) m
      (.val (.int 1) []) m := by
  have e : cmpFltOf ctxA.L.target .float = some .f32 := rfl
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  exact .cmpFlt (o := .gt) (t := true) e hnc (by decide +kernel)

end VerifiedCC.C.SemTestsIndetFloat
