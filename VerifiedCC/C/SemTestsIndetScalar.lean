/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsMemcpy
import VerifiedCC.IR.Instr.LoadV

/-!
# Tests of the C semantics: a non-character read of a scalar with an indeterminate byte

Tests of the fix of #574 (docs/C-SEMANTICS.md, *Bytes
and the uninitialised-read rule*; `c17-147`, now lifted, and `c17-145`).
The program, a reduction of #574's:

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
are defined. The read of `x` (chunk `.int 4 false`), with byte 0 still
`.undef`, picks a byte for it, writes it back, and reads the completed
bytes (`Mem.LoadV.wide`), as a character read of a never-written byte
does (`Mem.LoadChar.pick`). #574's own program, `p[0] += (saved = x,
0); return saved;`, has the same read of `x`, and its character read of
`p[0]` picks too.

Block 0 is `x` (4 bytes: byte 0 `.undef`, bytes 1 to 3 holding 1, 2 and
3 in place of the program's zeros, so the read is seen to keep each),
block 1 is `saved`.

* `x_read_picks`: for each byte `y`, the read of `x` may pick `y` for
  byte 0 and give the integer of `[y, 1, 2, 3]`;
* `x_read_only_picks`: every step of the read is such a pick, which
  leaves `x` holding the completed bytes;
* `x_reread`: a second read after the pick has the one result (the pick
  is kept, C-SEMANTICS `c17-145`);
* `saved_copy`: the assignment `saved = x` of a picked value writes its
  determinate bytes into `saved`;
* `return_saved_steps`, `add_saved_steps`: `return saved` and
  `saved + 1u` step for every pick.

The 6.3.2.1p2 control (a `register`-like `x`, whose read is undefined
in C17) is unchanged: the read gives `mixed` (`x_read_regLike`), and
`return saved` goes `wrong` (`return_saved_wrong`) and `saved + 1u` has
no step (`add_saved_no_step`), with controls on determinate values
(`return_saved_control`, `add_saved_control`).
-/

namespace VerifiedCC.C.SemTestsIndetScalar

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy

/-- `unsigned int`. -/
def uQT : QualType := .mk (.int .uint) {} none

/-- A live, writable `unsigned int` holding `bytes`, never placed. -/
def obj4 (bytes : Nat → AByte) : Block :=
  { size := 4, align := 4, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := fixTy uQT }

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
    next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The value the read of `x` gives. -/
def xVal : Val := .mixed [.undef, .int 1, .int 2, .int 3]

/-- `x` as an lvalue. -/
def xL : Ast.Expr := .mk (.var (.local "x")) uQT .lvalue default

/-- `saved` as an lvalue. -/
def savedL : Ast.Expr := .mk (.var (.local "saved")) uQT .lvalue default

/-- `saved` as an `unsigned` operand. -/
def savedE : Ast.Expr := .mk (.var (.local "saved")) uQT .rvalue default

/-- The lvalue conversion of `x`, its designator evaluated. -/
def loadX : RExpr := .op (.conv .lvalue xL false false []) uQT [.loc (.blk 0 0 .whole) []]

/-- The touch of the read of `x`. -/
def xTouch : Touch := ⟨false, 0, 0, 4, false, false, lvRepr xL, touchKind (.int 4 false) xL⟩

/-- An access resolved through a block pointer is in that block, at that
offset. -/
theorem resolve_blk {m : Mem} {b off n al b' off'} (h : Mem.Resolve m (.blk b off .whole) n al b' off') :
    b' = b ∧ off' = off := by
  cases h; exact ⟨rfl, rfl⟩

theorem aligned_x : Mem.Aligned isMem (.blk 0 0 .whole) 4 := aligned_of _ 0 xBlk 0 4 rfl (by decide) (by decide)

theorem aligned_saved : Mem.Aligned isMem (.blk 1 0 .whole) 4 := aligned_of _ 1 savedBlk 0 4 rfl (by decide) (by decide)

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

/-- `x`'s bytes once byte 0 is picked as `y`. -/
def xPicked (y : BitVec 8) : List (BitVec 8) := [y, 1, 2, 3]

/-- The value the read of `x` gives when it picks `y` for byte 0. -/
def xValP (y : BitVec 8) : Val := .int (intOfBytes false (xPicked y))

/-- The memory after the read of `x` picks `y` for byte 0 (`Mem.PickAt`:
only the `.undef` byte takes a byte of the list). -/
def isMemP (y : BitVec 8) : Mem :=
  isMem.update 0 (Mem.setBytes xBlk 0 (Mem.fillUndef (Mem.getBytes xBlk 0 4) [y, 0, 0, 0]))

/-- Filling `x`'s bytes from any four keeps bytes 1 to 3. -/
theorem picked_bytes (a b c d : BitVec 8) :
    Mem.getBytes (Mem.setBytes xBlk 0 (Mem.fillUndef (Mem.getBytes xBlk 0 4) [a, b, c, d])) 0 4 =
      (xPicked a).map .int := rfl

theorem exposeFrags_ints (m : Mem) (l : List (BitVec 8)) : Mem.ExposeFrags m (l.map .int) m := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .other (fun _ _ h => nomatch h) ih

theorem exposeFrags_ints_det {m m' : Mem} : ∀ {l : List (BitVec 8)}, Mem.ExposeFrags m (l.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | _ :: _, h => by cases h with | other _ h => exact exposeFrags_ints_det h

theorem intBytes_ints (m : Mem) : ∀ l : List (BitVec 8), m.intBytes (l.map .int) = some l
  | [] => rfl
  | x :: l => by
    have ih := intBytes_ints m l
    simp only [Mem.intBytes] at ih ⊢
    simp [List.mapM_cons, Mem.intByte, ih]

/-- Integer bytes decode as that integer, exposing nothing. -/
theorem decode_ints {m m' : Mem} {n : Nat} {s : Bool} {l : List (BitVec 8)} {v : Val}
    (h : Mem.Decode m (.int n s) (l.map .int) m' v) : m' = m ∧ v = .int (intOfBytes s l) := by
  cases h with
  | int he hi =>
    obtain rfl := exposeFrags_ints_det he
    rw [intBytes_ints] at hi; cases hi; exact ⟨rfl, rfl⟩
  | indet _ _ he hi =>
    obtain rfl := exposeFrags_ints_det he
    rw [intBytes_ints] at hi; cases hi

/-- The `Load` before the pick: `x`'s bytes decode as `xVal`. -/
theorem load_x : Mem.Load isMem (.int 4 false) 4 (.blk 0 0 .whole) 0 0 isMem xVal :=
  .mk (blk := xBlk) (.blk rfl rfl rfl (by decide) aligned_x) rfl (by rw [xBytes_eq]; exact decode_x_ok _)

/-- **The read of `x` picks**: for each byte `y`, the lvalue conversion of
`x` (`unsigned int`, chunk `.int 4 false`) may pick `y` for its
never-written byte 0, write it back, and read the completed bytes
(`Mem.LoadV.wide`; C17 6.2.6.1p5: `unsigned int` has no trap
representation here, so the read is an unspecified value). -/
theorem x_read_picks (y : BitVec 8) : Red ctxA loadX isMem (.val (xValP y) [xTouch]) (isMemP y) := by
  have hl : Mem.Load (isMemP y) (.int 4 false) 4 (.blk 0 0 .whole) 0 0 (isMemP y) (xValP y) :=
    .mk (.blk rfl rfl rfl (Nat.le_refl _) (aligned_of _ 0 _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (by change Mem.Decode (isMemP y) (.int 4 false) (Mem.getBytes (Mem.setBytes xBlk 0
              (Mem.fillUndef (Mem.getBytes xBlk 0 4) [y, 0, 0, 0])) 0 4) (isMemP y) (xValP y)
          rw [picked_bytes y 0 0 0]
          exact .int (exposeFrags_ints _ _) (intBytes_ints _ _))
  exact .load (c := .int 4 false) (al := 4) rfl rfl
    (.wide (xs := [y, 0, 0, 0]) rfl load_x rfl (.mk rfl rfl rfl ⟨0, Nat.zero_lt_succ _, rfl⟩) hl) (by simp [WriteClash])

/-- **... and only picks**: every step of the read gives the value of `x`'s
bytes with byte 0 picked as some `y`, and leaves `x` holding those
bytes (so later reads agree) and `saved` unchanged. -/
theorem x_read_only_picks (r : RExpr) (m' : Mem) (h : Red ctxA loadX isMem r m') :
    ∃ y, r = .val (xValP y) [xTouch] ∧
      (m'.blocks 0).map (fun blk => Mem.getBytes blk 0 4) = some ((xPicked y).map .int) ∧
      m'.blocks 1 = some savedBlk := by
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, uQT, xL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hr : ∀ {b off m₁ v₁}, Mem.Load isMem (.int 4 false) 4 (.blk 0 0 .whole) b off m₁ v₁ → b = 0 ∧ off = 0 :=
      fun h => by cases h with | mk hr _ _ => exact resolve_blk hr
    have hb : ∀ {b off m₁ v₁}, Mem.LoadV isMem (.int 4 false) 4 (.blk 0 0 .whole) b off m₁ v₁ → b = 0 ∧ off = 0 :=
      fun h => by
        obtain ⟨_, _, h⟩ := h.toLoad
        exact hr h
    obtain ⟨rfl, rfl⟩ := hb hl
    obtain ⟨xs, hx, hl⟩ := hl.wide_inv (blk := xBlk) (i := 0) rfl rfl rfl (by decide) rfl
    match xs, hx with
    | [a, b, c, d], _ =>
      cases hl with
      | mk hres hb' hd =>
        cases hres
        simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
        subst hb'
        change Mem.Decode _ (.int 4 false) (Mem.getBytes (Mem.setBytes xBlk 0
          (Mem.fillUndef (Mem.getBytes xBlk 0 4) [a, b, c, d])) 0 4) _ _ at hd
        rw [picked_bytes] at hd
        obtain ⟨rfl, rfl⟩ := decode_ints hd
        exact ⟨a, rfl, rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- **Repeated reads agree**: once the read picked `y`, a second read of
`x` has the one result `xValP y`, and leaves the memory as it is (the
pick was written back; `Mem.LoadV.wide` needs an `.undef` byte). -/
theorem x_reread (y : BitVec 8) (r : RExpr) (m' : Mem) (h : Red ctxA loadX (isMemP y) r m') :
    r = .val (xValP y) [xTouch] ∧ m' = isMemP y := by
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, uQT, xL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hdet : ∀ {b off m₁ v₁}, Mem.Load (isMemP y) (.int 4 false) 4 (.blk 0 0 .whole) b off m₁ v₁ →
        b = 0 ∧ off = 0 ∧ m₁ = isMemP y ∧ v₁ = xValP y := fun h => by
      cases h with
      | mk hres hb' hd =>
        cases hres
        simp only [isMemP, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
        subst hb'
        change Mem.Decode _ (.int 4 false) (Mem.getBytes (Mem.setBytes xBlk 0
          (Mem.fillUndef (Mem.getBytes xBlk 0 4) [y, 0, 0, 0])) 0 4) _ _ at hd
        rw [picked_bytes] at hd
        obtain ⟨rfl, rfl⟩ := decode_ints hd
        exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, h0⟩ := hl.toLoad
    obtain ⟨rfl, rfl, -, -⟩ := hdet h0
    cases hl with
    | wide _ _ hx hp _ =>
      cases hp with
      | mk hb' _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        simp only [isMemP, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
        subst hb'
        have : i < 4 := by rw [hx] at hi; exact hi
        rcases i with _ | _ | _ | _ | i
        all_goals first | omega | cases hu
    | other _ hl _ =>
      obtain ⟨-, -, rfl, rfl⟩ := hdet hl
      exact ⟨rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- The touch of the store of `saved = x`. -/
def savedTouch : Touch := ⟨true, 1, 0, 4, false, false, lvRepr savedL, touchKind (.int 4 false) savedL⟩

theorem aligned_savedP (y : BitVec 8) : Mem.Aligned (isMemP y) (.blk 1 0 .whole) 4 :=
  aligned_of _ 1 savedBlk 0 4 rfl (by decide) (by decide)

/-- **The copy**: `saved = x` with the value the read gave when it picked 0
(one byte the pick may choose) has a step, which writes `x`'s completed
bytes into `saved` (`Red.assign`, `Mem.encode`; C17 6.5.16.1p2). -/
theorem saved_copy (a : Ast.Expr) :
    ∃ r m', Red ctxA (.op (.assign savedL a) uQT [.loc (.blk 1 0 .whole) [], .val (xValP 0) [xTouch]]) (isMemP 0) r m' ∧
      r = .val (xValP 0) [xTouch, savedTouch] ∧
      (m'.blocks 1).map (fun blk => Mem.getBytes blk 0 4) = some ((xPicked 0).map .int) := by
  refine ⟨_, _, .assign rfl rfl ?_ (.mk (.blk rfl rfl rfl (by decide) (aligned_savedP 0)) rfl (by writable_bytes) rfl) ?_,
    rfl, ?_⟩
  · rintro (_ | _ | i) (_ | _ | j) f g hne hi hj ⟨u, hu, v, hv, -⟩ <;> simp_all
  · simp [WriteClash, xTouch]
  · simp [isMemP, isMem, Mem.commit, Mem.update, Mem.setBytes, Mem.getBytes, savedBlk, obj4]
    decide

/-- **The later use, `return saved` into `main`**: whatever byte the read
picked, the value returned is an integer (`Passable`), so the return
has its step into `main`, as in C17 (6.2.6.1p5, 3.19.3), from an
function whose result is not returned in memory (`Step.retInternal`).
This is
#574's `return saved`. -/
theorem return_saved_steps (y : BitVec 8) (L : Linked) (E : EnvSpec) (log : List Event) (k : Cont) (a : Act)
    (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) (m : Mem)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false) :
    ∃ s', s' ≠ .wrong ∧ Step L E log (.ret (xValP y) k a (.internal (.hole []) c k' a' :: stk) m) none s' :=
  ⟨_, by simp, .retInternal hrm (by simp [Passable, Val.Indet, xValP]) .here⟩

/-- **An arithmetic use**: `saved + 1u` (6.5.6) on the value of any pick
adds 1, modulo 2^32. -/
theorem add_saved_steps (y : BitVec 8) (b : Ast.Expr) (m : Mem) :
    Red ctxA (.op (.arith .add (.unsigned 32) savedE b false) uQT [.val (xValP y) [], .val (.int 1) []]) m
      (.val (.int (wrapU 32 (intOfBytes false (xPicked y) + 1))) []) m :=
  .arith rfl (by rintro (_ | _ | i) (_ | _ | j) <;> simp [Conflict]) (by simp [intArith])

/-! ### The 6.3.2.1p2 control: a `register`-like `x`

C17 6.3.2.1p2: an automatic object that could have been declared
`register` (its address never taken) and is uninitialised makes the
lvalue conversion undefined. The model keeps that case as it was: such a
block (`Block.regLike`) reads as `mixed` (`Mem.LoadV.other`; no pick,
`Mem.PickAt` needs a block that is not `register`-like), and a use that
needs the value goes `wrong` (docs/C-SEMANTICS.md, `c17-2`). -/

/-- `x` as a `register`-like block (no address taken): a synthetic memory
state, since the program's character writes take `x`'s address and so
make it not `register`-like (`regLikeIn`); it isolates `LoadV`'s
premise for the 6.3.2.1p2 case. -/
def xBlkR : Block := { xBlk with regLike := true }

/-- The memory with `register`-like `x`. -/
def isMemR : Mem :=
  { blocks := fun b => if b = 0 then some xBlkR else if b = 1 then some savedBlk else none,
    next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **The read of a `register`-like `x`** gives `mixed [undef, 1, 2, 3]`,
and nothing else. -/
theorem x_read_regLike :
    Red ctxA loadX isMemR (.val xVal [xTouch]) isMemR ∧
      ∀ r m', Red ctxA loadX isMemR r m' → r = .val xVal [xTouch] ∧ m' = isMemR := by
  have hl : Mem.Load isMemR (.int 4 false) 4 (.blk 0 0 .whole) 0 0 isMemR xVal :=
    .mk (blk := xBlkR) (.blk rfl rfl rfl (by decide) (aligned_of _ 0 xBlkR 0 4 rfl (by decide) (by decide))) rfl
      (by change Mem.Decode isMemR (.int 4 false) xBytes isMemR xVal; exact decode_x_ok _)
  refine ⟨.load (c := .int 4 false) (al := 4) rfl rfl (.other (by simp) hl fun _ _ => ⟨_, rfl, .inl rfl⟩)
    (by simp [WriteClash]), ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, uQT, xL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hdet : ∀ {b off m₁ v₁}, Mem.Load isMemR (.int 4 false) 4 (.blk 0 0 .whole) b off m₁ v₁ →
        b = 0 ∧ off = 0 ∧ m₁ = isMemR ∧ v₁ = xVal := fun h => by
      obtain ⟨hr, hb, hd⟩ := h
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hb
      change Mem.Decode isMemR (.int 4 false) xBytes _ _ at hd
      obtain ⟨rfl, rfl⟩ := decode_x _ _ _ hd
      exact ⟨rfl, rfl, rfl, rfl⟩
    cases hl with
    | wide _ _ _ hp _ =>
      cases hp with
      | mk hb _ hr hex =>
        simp only [isMemR] at hb
        split at hb
        · cases hb; cases hr
        · split at hb
          · cases hb; obtain ⟨_, _, hu⟩ := hex; cases hu
          · cases hb
    | other _ hl _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet hl
      exact ⟨rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- **The use of the `register`-like read, `return saved` into `main`**:
returning `xVal` goes `wrong` (`Step.retIndetUB`, the value is not
`Passable`), and that is the return's only step (C17 6.3.2.1p2: the
read was undefined). -/
theorem return_saved_wrong (L : Linked) (E : EnvSpec) (log : List Event) (k : Cont) (a : Act)
    (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) (m : Mem) :
    Step L E log (.ret xVal k a (.internal e c k' a' :: stk) m) none .wrong ∧
      ∀ ev s', Step L E log (.ret xVal k a (.internal e c k' a' :: stk) m) ev s' → ev = none ∧ s' = .wrong := by
  have hnp : ¬ Passable m xVal := by simp [Passable, Val.Indet, xVal]
  refine ⟨.retIndetUB hnp, fun ev s' h => ?_⟩
  cases h with
  | retInternal _ hp _ => exact absurd hp hnp
  | retIndetUB _ => exact ⟨rfl, rfl⟩
  | retOut hne _ _ _ _ => exact absurd rfl (hne _ _ _ _ _)
  | retOutRefused hne _ _ _ _ => exact absurd rfl (hne _ _ _ _ _)
  | retOutMemRefused hne => exact absurd rfl (hne _ _ _ _ _)
  | retOutMemGone hne => exact absurd rfl (hne _ _ _ _ _)
  | _ => first | exact ⟨rfl, rfl⟩ | contradiction | simp_all

/-- **The control**: returning a determinate value into `main` has the
return step (from a function whose result is not returned in memory),
so the refusal
in `return_saved_wrong` is the value's. -/
theorem return_saved_control (L : Linked) (E : EnvSpec) (log : List Event) (k : Cont) (a : Act)
    (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) (m : Mem)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false) :
    ∃ s', s' ≠ .wrong ∧ Step L E log (.ret (.int 0) k a (.internal (.hole []) c k' a' :: stk) m) none s' :=
  ⟨_, by simp, .retInternal hrm (by simp [Passable, Val.Indet]) .here⟩

/-- **An arithmetic use of the `register`-like read**: `saved + 1u` on
`xVal` has no step. -/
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
