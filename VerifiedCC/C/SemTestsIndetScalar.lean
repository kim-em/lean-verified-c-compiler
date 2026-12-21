/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsMemcpy
import VerifiedCC.IR.Instr.LoadV

/-!
# Regression tests of the C semantics: a non-character read of a scalar with an indeterminate byte

Definitions-only tests that pin a case less defined than C17
(docs/C-SEMANTICS.md, *Bytes and the uninitialised-read rule*,
`c17-147`; issue #574). The program, a reduction of #574's that the
driver also accepts:

```c
unsigned f(void) {
    unsigned x;
    unsigned char *p = (unsigned char *)&x;
    p[1] = 0;
    p[2] = 0;
    p[3] = 0;
    unsigned saved = x;
    return saved + 1u;   /* or: return saved; */
}
int main(void) { return (int)f(); }
```

On this target `unsigned int` has no padding and no trap
representation, so C17 gives the read of `x` an unspecified value
(6.2.6.1p5, 3.19.2, 3.19.3), and both `saved + 1u` and `return saved`
are defined. Here the read of `x` (chunk `.int 4 false`), with byte 0
still `.undef`, gives a `mixed` value; copying it into `saved` is
defined, but `saved + 1u` has no step (`Red.arith` needs integers;
`Step.exprUB`), and `return saved` into `main` goes `wrong`
(`Step.retIndetUB`). #574's own program, `p[0] += (saved = x, 0);
return saved;`, goes `wrong` earlier, at the compound assignment: its
character read of the never-written `p[0]` gives `undef` too, a separate
loss (docs/C-SEMANTICS.md, *Using an indeterminate value* of *Not yet
kept out*, which #267's C1 lifts). These tests pin the scalar read
alone.

Block 0 is `x` (4 bytes: byte 0 `.undef`, bytes 1 to 3 holding 1, 2 and 3 in place of the
program's zeros, so the copy is seen to keep each), block 1 is
`saved`.

* `x_read_mixed`: the lvalue conversion of `x` gives
  `mixed [undef, 1, 2, 3]`, and nothing else;
* `saved_copy`: the assignment `saved = x` of that value has a step,
  which writes `x`'s bytes into `saved` unchanged;
* `return_saved_wrong`: returning that value into `main` goes `wrong`,
  and that is the return's only step;
* `return_saved_control`: returning a determinate value (0, one C17
  allows for the C example) has the return step into `main`, so
  `return_saved_wrong` is not vacuous;
* `add_saved_no_step`: `saved + 1u` on that value has no step, where on
  an integer it has one (`add_saved_control`).

These pin today's behaviour. When #574 is lifted (#267's C3 widened to
scalars, or a dedicated follow-up) by changing the load's result,
`x_read_mixed` fails; a lift that keeps `mixed` at the load and resolves
it at the use leaves it passing, and fails a consumer test only where it
changes the relation at the state that test asserts. The consumer
tests take `xVal` as given, so they may still pass: they are then
reassessed against the chosen fix and replaced by tests of the defined
uses.
-/

namespace VerifiedCC.C.SemTestsIndetScalar

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy

/-- `unsigned int`. -/
def uQT : QualType := .mk (.int .uint) {} none

/-- A live, writable `unsigned int` holding `bytes`, never placed. -/
def obj4 (bytes : Nat → AByte) : Block :=
  { size := 4, align := 4, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, volatile := [], owner := .unit, ty := fixTy uQT }

/-- `x` after its bytes 1 to 3 are written: byte 0 never written. The
fixture's known bytes are 1, 2 and 3 (the program writes zeros), so the
copy is seen to keep each of them. -/
def xBlk : Block := obj4 fun j => if j = 0 then .undef else .int (BitVec.ofNat 8 j)

/-- `saved` before the synthetic assignment `saved = x` (sentinel bytes
`0xaa`, standing for its storage before the copy; the sentinel shows
each byte of the copy). -/
def savedBlk : Block := obj4 fun _ => .int 0xaa

/-- The memory before `saved = x`. -/
def isMem : Mem :=
  { blocks := fun b => if b = 0 then some xBlk else if b = 1 then some savedBlk else none,
    next := 2, clock := 2, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The value the read of `x` gives. -/
def xVal : Val := .mixed [.undef, .int 1, .int 2, .int 3]

/-- `x` as an lvalue. -/
def xL : Ast.Expr := .mk (.var (.local "x")) uQT .lvalue default

/-- `saved` as an lvalue. -/
def savedL : Ast.Expr := .mk (.var (.local "saved")) uQT .lvalue default

/-- `saved` as an `unsigned` operand. -/
def savedE : Ast.Expr := .mk (.var (.local "saved")) uQT .rvalue default

/-- The lvalue conversion of `x`, its designator evaluated. -/
def loadX : RExpr := .op (.conv .lvalue xL false false) uQT [.loc (.blk 0 0) []]

/-- The touch of the read of `x`. -/
def xTouch : Touch := ⟨false, 0, 0, 4, false, false, lvRepr xL, touchKind (.int 4 false) xL⟩

/-- An access resolved through a block pointer is in that block, at that
offset. -/
theorem resolve_blk {m : Mem} {b off n al b' off'} (h : Mem.Resolve m (.blk b off) n al b' off') :
    b' = b ∧ off' = off := by
  cases h; exact ⟨rfl, rfl⟩

theorem aligned_x : Mem.Aligned isMem (.blk 0 0) 4 := aligned_of _ 0 xBlk 0 4 rfl (by decide) (by decide)

theorem aligned_saved : Mem.Aligned isMem (.blk 1 0) 4 := aligned_of _ 1 savedBlk 0 4 rfl (by decide) (by decide)

/-- The bytes of `x`. -/
def xBytes : List AByte := [.undef, .int 1, .int 2, .int 3]

theorem xBytes_eq : Mem.getBytes xBlk 0 (Chunk.int 4 false).size = xBytes := by decide

/-- Bytes with no pointer fragment expose nothing. -/
theorem exposeFrags_xBytes (m : Mem) : Mem.ExposeFrags m xBytes m :=
  .other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
    (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) .nil)))

theorem exposeFrags_xBytes_det {m m' : Mem} (h : Mem.ExposeFrags m xBytes m') : m' = m := by
  cases h with
  | other _ h => cases h with
    | other _ h => cases h with
      | other _ h => cases h with
        | other _ h => cases h; rfl

/-- The only decoding of `x`'s bytes as `unsigned int` is `xVal`. -/
theorem decode_x (m m' : Mem) (v : Val) (h : Mem.Decode m (.int 4 false) xBytes m' v) : m' = m ∧ v = xVal := by
  cases h with
  | int he hi =>
    obtain rfl := exposeFrags_xBytes_det he
    simp [xBytes, Mem.intBytes, Mem.intByte] at hi
  | indet _ _ he _ =>
    obtain rfl := exposeFrags_xBytes_det he
    simp [xBytes, xVal, Chunk.isByte, Chunk.size, Mem.intAByte, Mem.intByte]

theorem decode_x_ok (m : Mem) : Mem.Decode m (.int 4 false) xBytes m xVal := by
  have h := Mem.Decode.indet (c := .int 4 false) (by decide) (by decide) (exposeFrags_xBytes m)
    (by simp [xBytes, Mem.intBytes, Mem.intByte])
  simpa [xBytes, xVal, Chunk.isByte, Chunk.size, Mem.intAByte, Mem.intByte] using h

/-- **The read of `x`**: the lvalue conversion of `x` (`unsigned int`,
chunk `.int 4 false`) gives `mixed [undef, 1, 2, 3]`, with the read of
`x` as its footprint, and nothing else, where C17 gives an unspecified
value (6.2.6.1p5: `unsigned int` has no trap representation here). -/
theorem x_read_mixed :
    Red ctxA loadX isMem (.val xVal [xTouch]) isMem ∧
      ∀ r m', Red ctxA loadX isMem r m' → r = .val xVal [xTouch] ∧ m' = isMem := by
  have hl : Mem.Load isMem (.int 4 false) 4 (.blk 0 0) 0 0 isMem xVal :=
    .mk (blk := xBlk) (.blk rfl rfl rfl (by decide) aligned_x) rfl
      (by rw [xBytes_eq]; exact decode_x_ok _)
  refine ⟨.load (c := .int 4 false) (al := 4) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (by simp [WriteClash]), ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, uQT, xL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    change Mem.Decode isMem (.int 4 false) xBytes _ _ at hd
    obtain ⟨rfl, rfl⟩ := decode_x _ _ _ hd
    exact ⟨rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- The touch of the store of `saved = x`. -/
def savedTouch : Touch := ⟨true, 1, 0, 4, false, false, lvRepr savedL, touchKind (.int 4 false) savedL⟩

/-- **The copy**: `saved = x` with the value the read gave has a step,
which writes `x`'s abstract bytes into `saved` unchanged (`Red.assign`,
`Mem.encode`; the assignment is C17 6.5.16.1p2's, and a copy needs
no determinate value). -/
theorem saved_copy (a : Ast.Expr) :
    ∃ r m', Red ctxA (.op (.assign savedL a) uQT [.loc (.blk 1 0) [], .val xVal [xTouch]]) isMem r m' ∧
      r = .val xVal [xTouch, savedTouch] ∧
      (m'.blocks 1).map (fun blk => Mem.getBytes blk 0 4) = some [.undef, .int 1, .int 2, .int 3] := by
  refine ⟨_, _, .assign rfl rfl ?_ (.mk (.blk rfl rfl rfl (by decide) aligned_saved) rfl rfl rfl) ?_, rfl, ?_⟩
  · rintro (_ | _ | i) (_ | _ | j) f g hne hi hj ⟨u, hu, v, hv, -⟩ <;> simp_all
  · simp [WriteClash, xTouch]
  · simp [isMem, Mem.commit, Mem.update, Mem.setBytes, Mem.getBytes, savedBlk, obj4]
    decide

/-- **The later use, `return saved` into `main`**: returning that value
goes `wrong` (`Step.retIndetUB`, the value is not `Passable`), and that
is the return's only step, where C17 returns the unspecified value. -/
theorem return_saved_wrong (L : Linked) (E : EnvSpec) (log : List Event) (k : Cont) (a : Act)
    (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) (m : Mem) :
    Step L E log (.ret xVal k a (.internal e c k' a' :: stk) m) none .wrong ∧
      ∀ ev s', Step L E log (.ret xVal k a (.internal e c k' a' :: stk) m) ev s' → ev = none ∧ s' = .wrong := by
  have hnp : ¬ Passable m xVal := by simp [Passable, Val.Indet, xVal]
  refine ⟨.retIndetUB hnp, fun ev s' h => ?_⟩
  cases h with
  | retInternal hp _ => exact absurd hp hnp
  | retIndetUB _ => exact ⟨rfl, rfl⟩
  | retOut hne _ _ _ _ => exact absurd rfl (hne _ _ _ _ _)
  | retOutRefused hne _ _ _ _ => exact absurd rfl (hne _ _ _ _ _)
  | retOutMemRefused hne => exact absurd rfl (hne _ _ _ _ _)
  | retOutMemMissingRefused hne => exact absurd rfl (hne _ _ _ _ _)
  | retOutMemGone hne => exact absurd rfl (hne _ _ _ _ _)
  | _ => first | exact ⟨rfl, rfl⟩ | contradiction | simp_all

/-- **The control**: returning a determinate value into `main` (0, one of
the values C17 allows for the C example) has the return step, so the refusal in
`return_saved_wrong` is the value's. -/
theorem return_saved_control (L : Linked) (E : EnvSpec) (log : List Event) (k : Cont) (a : Act)
    (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) (m : Mem) :
    ∃ s', s' ≠ .wrong ∧ Step L E log (.ret (.int 0) k a (.internal (.hole []) c k' a' :: stk) m) none s' :=
  ⟨_, by simp, .retInternal (by simp [Passable, Val.Indet]) .here⟩

/-- **An arithmetic use**: `saved + 1u` (6.5.6) on that value has no
step, where C17 adds 1 to the unspecified value. -/
theorem add_saved_no_step (b : Ast.Expr) (f₁ f₂ : Footprint) (m : Mem) :
    ¬ ∃ r m', Red ctxA (.op (.arith .add (.unsigned 32) savedE b false) uQT [.val xVal f₁, .val (.int 1) f₂]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | farith hk _ _ => simp [arithFltOf] at hk
  | _ => first | contradiction | simp_all [xVal]

/-- The control of `add_saved_no_step`: on an integer (0), `saved + 1u`
gives 1. -/
theorem add_saved_control (b : Ast.Expr) (m : Mem) :
    Red ctxA (.op (.arith .add (.unsigned 32) savedE b false) uQT [.val (.int 0) [], .val (.int 1) []]) m
      (.val (.int 1) []) m :=
  .arith rfl (by rintro (_ | _ | i) (_ | _ | j) <;> simp [Conflict]) (by decide)

end VerifiedCC.C.SemTestsIndetScalar
