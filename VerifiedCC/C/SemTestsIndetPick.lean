/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsIndet
import VerifiedCC.C.SemTestsIndetScalar
import VerifiedCC.C.SemTestsVolatile

/-!
# Tests of the C semantics: wide picks of indeterminate bytes (#574)

Tests of `Mem.LoadV.wide` (docs/C-SEMANTICS.md, *Bytes
and the uninitialised-read rule*, `c17-145`; `c17-147` lifted) beyond
the `unsigned` witness (`SemTestsIndetScalar`), the `int` read
(`SemTestsIndet.int_read_picks`, `int_read_is_pick`) and the floating
reads (`SemTestsIndetFloat`):

* `long_read_picks`, `long_read_is_pick`: an 8-byte `long` with no byte
  written reads as the integer of any eight picked bytes, and only so;
* `addR_picked_ub`, `incR_picked_ub`: `x += 1` and `x++` on a
  never-written `int x` whose address was taken are undefined
  (`RedUB.picked`): the pick `INT_MAX` overflows (C17 6.5p5); the
  judgement is over every pick, not an angelic one;
* `vol_wide_read_picks`: a volatile `int` read of a block that is not
  `register`-like, with a never-written byte, picks that byte and emits
  its event (`VolStep.load` reads by `Mem.LoadV`).
-/

namespace VerifiedCC.C.SemTestsIndetPick

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy ctxA blk0 mem1 fixTy fxQ fxInt fxLong)
open VerifiedCC.C.SemTestsIndet (uBlk uMem pick4Mem pick4_bytes lc rvI1 intMax noConflict_nil_left)
open VerifiedCC.C.SemTestsIndetScalar (exposeFrags_ints exposeFrags_ints_det intBytes_ints decode_ints)

/-! ### `long` -/

/-- A never-written `long`, not `register`-like (block 0). -/
def lBlk : Block := blk0 fxLong 8 8 (.object true) .unit none false .undef
def lMem : Mem := mem1 lBlk

/-- `lMem` once its eight bytes are picked as `xs`. -/
def pick8Mem (xs : List (BitVec 8)) : Mem :=
  lMem.update 0 (Mem.setBytes lBlk 0 (Mem.fillUndef (Mem.getBytes lBlk 0 8) xs))

theorem undefs_exposeFrags (m : Mem) :
    Mem.ExposeFrags m [.undef, .undef, .undef, .undef, .undef, .undef, .undef, .undef] m := by
  repeat' first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_

/-- The `Load` of the never-written `long`: its bytes, `.mixed`. -/
theorem long_load_mixed :
    lMem.Load (.int 8 true) 1 (.blk 0 0 .whole) 0 0 lMem
      (.mixed [.undef, .undef, .undef, .undef, .undef, .undef, .undef, .undef]) :=
  .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp) (undefs_exposeFrags _) rfl)

theorem pick8_bytes (a b c d e f g h : BitVec 8) :
    Mem.getBytes (Mem.setBytes lBlk 0 (Mem.fillUndef (Mem.getBytes lBlk 0 8) [a, b, c, d, e, f, g, h])) 0 8 =
      [a, b, c, d, e, f, g, h].map .int := rfl

/-- **A never-written `long` reads as any picked bytes** (C17 6.2.6.1p5,
6.2.6.2p1-2: no trap representation). -/
theorem long_read_picks (a b c d e f g h : BitVec 8) :
    lMem.LoadV (.int 8 true) 1 (.blk 0 0 .whole) 0 0 (pick8Mem [a, b, c, d, e, f, g, h])
      (.int (intOfBytes true [a, b, c, d, e, f, g, h])) :=
  .wide (xs := [a, b, c, d, e, f, g, h]) rfl long_load_mixed rfl (.mk rfl rfl rfl ⟨0, by simp, rfl⟩)
    (.mk (.blk rfl rfl rfl (Nat.le_refl _) (fun _ _ => Nat.mod_one _)) rfl
      (by show Mem.Decode _ _ (Mem.getBytes (Mem.setBytes lBlk 0
              (Mem.fillUndef (Mem.getBytes lBlk 0 8) [a, b, c, d, e, f, g, h])) 0 8) _ _
          rw [pick8_bytes]
          exact .int (exposeFrags_ints _ _) (intBytes_ints _ _)))

/-- **... and only so**: every read is the integer of eight picked bytes,
written back. -/
theorem long_read_is_pick {b off : Nat} {m' : Mem} {v : Val}
    (h : lMem.LoadV (.int 8 true) 1 (.blk 0 0 .whole) b off m' v) :
    ∃ xs, xs.length = 8 ∧ m' = pick8Mem xs ∧ v = .int (intOfBytes true xs) := by
  obtain ⟨_, _, h0⟩ := h.toLoad
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ off = 0 := by cases h0 with | mk hr _ _ => cases hr; exact ⟨rfl, rfl⟩
  obtain ⟨xs, hx, hl⟩ := h.wide_inv (blk := lBlk) (i := 0) rfl rfl rfl (by decide) rfl
  match xs, hx with
  | [a, b, c, d, e, f, g, h], _ =>
    cases hl with
    | mk hres hb' hd =>
      cases hres
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      change Mem.Decode _ (.int 8 true) (Mem.getBytes (Mem.setBytes lBlk 0
        (Mem.fillUndef (Mem.getBytes lBlk 0 8) [a, b, c, d, e, f, g, h])) 0 8) _ _ at hd
      rw [pick8_bytes] at hd
      obtain ⟨rfl, rfl⟩ := decode_ints hd
      exact ⟨_, rfl, rfl, rfl⟩

/-! ### `x += 1` and `x++` on a never-written `int` -/

/-- `INT_MAX`'s bytes. -/
def maxBytes : List (BitVec 8) := [0xff, 0xff, 0xff, 0x7f]

/-- After the pick, every successful read of `x` has the one result: the
picked bytes' integer, the memory unchanged (no byte is `.undef` any
more). -/
theorem pick4_stable {a b c d : BitVec 8} {al : Nat} {b' off : Nat} {m' : Mem} {v : Val}
    (h : (pick4Mem [a, b, c, d]).LoadV (.int 4 true) al (.blk 0 0 .whole) b' off m' v) :
    b' = 0 ∧ off = 0 ∧ m' = pick4Mem [a, b, c, d] ∧ v = .int (intOfBytes true [a, b, c, d]) := by
  have hdet : ∀ {b' off m₁ v₁}, (pick4Mem [a, b, c, d]).Load (.int 4 true) al (.blk 0 0 .whole) b' off m₁ v₁ →
      b' = 0 ∧ off = 0 ∧ m₁ = pick4Mem [a, b, c, d] ∧ v₁ = .int (intOfBytes true [a, b, c, d]) := fun h => by
    cases h with
    | mk hres hb' hd =>
      cases hres
      simp only [pick4Mem, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      change Mem.Decode _ (.int 4 true) (Mem.getBytes (Mem.setBytes uBlk 0
        (Mem.fillUndef (Mem.getBytes uBlk 0 4) [a, b, c, d])) 0 4) _ _ at hd
      rw [pick4_bytes] at hd
      exact ⟨rfl, rfl, (decode_ints (l := [a, b, c, d]) hd).1, (decode_ints (l := [a, b, c, d]) hd).2⟩
  obtain ⟨_, _, h0⟩ := h.toLoad
  obtain ⟨rfl, rfl, -, -⟩ := hdet h0
  cases h with
  | wide _ _ hx hp _ =>
    cases hp with
    | mk hb' _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      simp only [pick4Mem, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      have : i < 4 := by rw [hx] at hi; exact hi
      rcases i with _ | _ | _ | _ | i
      all_goals first | omega | cases hu
  | other _ hl _ => exact hdet hl

/-- `int`'s chunk. -/
theorem acc_int : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lc intTy).ty = some (.int 4 true, 4) := rfl

theorem aligned_u : Mem.Aligned uMem (.blk 0 0 .whole) 4 :=
  SemTestsR1.aligned_of _ 0 uBlk 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)

/-- `x += 1`, `x` an `int`. -/
def addN : ExprNode := .compoundAssign .add (.signed 32) (lc intTy) rvI1 intTy .usualArith .assign false
def addR : RExpr := .op addN intTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

/-- With `x` picked as `INT_MAX`, `x + 1` overflows `int`: no step. -/
theorem addR_no_step_at_max : ¬ ∃ r' m', Red ctxA addR (pick4Mem maxBytes) r' m' := by
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc _ hl hc₁ hk har =>
    rw [acc_int] at hacc; cases hacc
    obtain ⟨-, -, rfl, rfl⟩ := pick4_stable hl
    cases hc₁ with
    | int _ _ hdst =>
      cases hdst
      simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
      have hov : intArith .add true 32 (convInt ctxA.L.target .int (intOfBytes true [255, 255, 255, 127])) 1 = none := by decide
      rw [hov] at har; cases har
    | _ => contradiction
  | fcompound _ _ _ _ _ hf => simp [arithFltOf] at hf

/-- **`x += 1` on a never-written `int x` is undefined** (`RedUB.picked`):
in the execution that picks `INT_MAX` the sum overflows (C17 6.5p5). -/
theorem addR_picked_ub : RedUB ctxA addR uMem :=
  .picked (xs := maxBytes) .refl ⟨_, _, .int 4 true, 4, rfl, acc_int, rfl, rfl, .blk rfl rfl rfl (by decide) aligned_u⟩
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ⟨by simp [RExpr.done], rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩
    addR_no_step_at_max

/-- `x++`, `x` an `int`. -/
def incR : RExpr := .op (.incDec false true (lc intTy) (.signed 32) intTy false) intTy [.loc (.blk 0 0 .whole) []]

/-- With `x` picked as `INT_MAX`, `x + 1` overflows `int`: no step. -/
theorem incR_no_step_at_max : ¬ ∃ r' m', Red ctxA incR (pick4Mem maxBytes) r' m' := by
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | incDec _ hacc htl htc hk hl har =>
    rw [acc_int] at hacc; cases hacc
    obtain ⟨-, -, rfl, he⟩ := pick4_stable hl
    cases he
    simp only [lc, intTy, Ast.Expr.ty, QualType.ty, CType.int.injEq, intKindIn, Option.some.injEq] at htl htc; subst htl; subst htc
    simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
    have hov : intArith .add true 32 (convInt ctxA.L.target .int (intOfBytes true [255, 255, 255, 127])) 1 = none := by decide
    simp only [if_true] at har; rw [hov] at har; cases har
  | fincDec _ _ hf => simp [arithFltOf] at hf

/-- **`x++` on a never-written `int x` is undefined** (`RedUB.picked`),
for the same pick. -/
theorem incR_picked_ub : RedUB ctxA incR uMem :=
  .picked (xs := maxBytes) .refl ⟨_, _, .int 4 true, 4, rfl, acc_int, rfl, rfl, .blk rfl rfl rfl (by decide) aligned_u⟩
    (.mk rfl rfl rfl ⟨0, by decide, rfl⟩) ⟨by simp [RExpr.done], rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩
    incR_no_step_at_max

/-! ### A volatile wide read -/

open VerifiedCC.C.SemTestsVolatile (L blk mem vload vI2 resolve4 reveal_update_known)

/-- `volatile int v[2]`'s bytes with byte 4 (`v[1]`'s first) never written. -/
def holey : Nat → AByte := fun i => if i = 4 then .undef else .int 0

theorem holey_bytes : Mem.getBytes (blk 8 holey vI2) 4 4 = [.undef, .int 0, .int 0, .int 0] := rfl

/-- The `Load` before the pick: `mixed`. -/
theorem vol_load_mixed :
    (mem 8 holey vI2).Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4 (mem 8 holey vI2)
      (.mixed [.undef, .int 0, .int 0, .int 0]) :=
  .mk (resolve4 (Nat.le_refl _)) rfl
    (by rw [show Chunk.size (.int 4 true) = 4 from rfl, holey_bytes]
        exact .indet (by simp) (by simp)
          (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h)
            (.other (fun _ _ h => nomatch h) (.other (fun _ _ h => nomatch h) .nil))))
          (by simp [Mem.intBytes, Mem.intByte]))

/-- **A volatile `int` read of a never-written byte picks** (coordinator
ruling (a)): with `y` picked for byte 4, the read of `v[1]` steps, emits
its event, and yields the integer of `[y, 0, 0, 0]`. -/
theorem vol_wide_read_picks {a : Act} (y : BitVec 8) :
    ∃ ev fp m', VolStep L a vload (mem 8 holey vI2) ev (.val (.int (intOfBytes true [y, 0, 0, 0])) fp) m' := by
  let mP := (mem 8 holey vI2).update 0
    (Mem.setBytes (blk 8 holey vI2) 4 (Mem.fillUndef (Mem.getBytes (blk 8 holey vI2) 4 4) [y, 0, 0, 0]))
  have hl : mP.Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4 mP (.int (intOfBytes true [y, 0, 0, 0])) :=
    .mk (.blk rfl rfl rfl (Nat.le_refl _)
        (SemTestsVolatile.aligned0 (bk := Mem.setBytes (blk 8 holey vI2) 4
          (Mem.fillUndef (Mem.getBytes (blk 8 holey vI2) 4 4) [y, 0, 0, 0])) rfl rfl (by decide))) rfl
      (by change Mem.Decode mP (.int 4 true) ([y, 0, 0, 0].map .int) mP _
          exact .int (exposeFrags_ints _ _) (intBytes_ints _ _))
  obtain ⟨m₁, base, hr⟩ := reveal_update_known (m := mem 8 holey vI2) (b := 0) (bk := blk 8 holey vI2) (off := 4)
    (bs := Mem.fillUndef (Mem.getBytes (blk 8 holey vI2) 4 4) [y, 0, 0, 0]) rfl rfl
  exact ⟨_, _, _, .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) rfl rfl
    (.wide (xs := [y, 0, 0, 0]) rfl vol_load_mixed rfl (.mk rfl rfl rfl ⟨0, Nat.zero_lt_succ _, rfl⟩) hl)
    (by simp [WriteClash]) hr (.int rfl)⟩

end VerifiedCC.C.SemTestsIndetPick
