/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsAtomics
import VerifiedCC.C.SemTestsIndetPick

/-!
# Tests of the C semantics: atomic reads pick (docs/design/ATOMICS.md, A5-1b)

An atomic read is the ordinary read (`Mem.ALoad`, `Mem.ARmw`'s read and
`Mem.ACasFail` are `Mem.LoadV`): an indeterminate byte of an object that
is not `register`-like is picked as an ordinary read picks it, at a chunk
that picks (`Chunk.picks`), and an operation with no step for some pick
is undefined (`AtomicUBSome.pickedRMW` and the others,
docs/C-SEMANTICS.md, *Atomics*, *Picked reads*). Over the never-written
four-byte object of `SemTestsIndet` (`uMem`, block 0):

* `bool_aload_no_pick`: an atomic read at `_Bool`'s chunk, which does not
  pick, of its never-written byte reads `.undef`;
* `char_aload_picks`: at a character's chunk it reads any picked byte;
* `add_picked_no_step`, `add_picked_ub`: `x += 1` on an uninitialised
  `_Atomic int` has no step once `x` is picked as `INT_MAX` (C17 6.5p5,
  6.5.16.2p3), so it is undefined (`AtomicUBSome.pickedRMW`);
* `fetch_add_picked_steps`, `fetch_add_not_ub`: `atomic_fetch_add`
  (`SemTestsAtomics.fetchAddOp`, computed in `unsigned int`, wrapping,
  7.17.7.5p3) has a step for every pick in every placement, so no rule of
  `AtomicUBSome` makes it undefined;
* `bool_no_atomic_pick`, `bool_cas_atomic_pick`: the picked rules read
  an `_Atomic _Bool` at `_Bool`'s chunk, which does not pick, except a
  compare-exchange, at `casChunk`'s, which does;
* `intPtrAdd_not_picked`: an operation outside the slice
  (`AtomicNodeIn`) is stuck, not undefined by a pick.
-/

namespace VerifiedCC.C.SemTestsAtomicPick

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (ctxA blk0 mem1)
open VerifiedCC.C.SemTestsIndet (uBlk uMem pickMem pick_read pick4Mem pick4_bytes revealMore_one)
open VerifiedCC.C.SemTestsIndetPick (maxBytes pick4_stable aligned_u)
open VerifiedCC.C.SemTestsIndetScalar (exposeFrags_ints intBytes_ints)
open VerifiedCC.C.SemTestsAtomics (aIntTy aBoolTy lv rmwR addOp fetchAddOp accNV_aInt conv_int)

/-! ### `_Bool` reads never pick; character reads do -/

/-- **An atomic `_Bool` read of a never-written byte reads `.undef`**: its
chunk does not pick (`Chunk.picks`; a byte other than 0 or 1 is a
non-value representation, C17 6.2.6.1p5), so `Mem.ALoad` is `Mem.Load`
there. -/
theorem bool_aload_no_pick {o : MemOrder} {b off : Nat} {m' : Mem} {v : Val}
    (h : Mem.ALoad o uMem .bool 1 (.blk 0 0 .whole) b off m' v) : v = .undef := by
  have h' : uMem.Load .bool 1 (.blk 0 0 .whole) b off m' v := Mem.LoadV.load_of_nonPick h rfl
  cases h' with
  | mk hr hb hd =>
    cases hr
    simp only [uMem, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    have hg : Mem.getBytes uBlk 0 Chunk.bool.size = [.undef] := by simp [Mem.getBytes, uBlk, blk0, Chunk.size]
    rw [hg] at hd
    generalize hk : Chunk.bool = c at hd
    cases hd with
    | indet => subst hk; rfl
    | bool _ hi => simp [Mem.intBytes, Mem.intByte] at hi
    | int _ hi => simp [Mem.intBytes, Mem.intByte] at hi
    | _ => cases hk

/-- **An atomic `unsigned char` read of it picks**: it reads any byte `x`. -/
theorem char_aload_picks (o : MemOrder) (x : BitVec 8) :
    Mem.ALoad o uMem (.int 1 false) 1 (.blk 0 0 .whole) 0 0 (pickMem x) (.int (intOfBytes false [x])) :=
  pick_read false x

/-! ### `x += 1`: undefined for the pick `INT_MAX` -/

/-- `x += 1` on the `_Atomic int` at block 0. -/
abbrev addR : RExpr := rmwR addOp false 1

/-- With `x` picked as `INT_MAX`, `x + 1` overflows `int`: no step. -/
theorem add_picked_no_step : ¬ ∃ acc r' m', AtomicStep ctxA addR (pick4Mem maxBytes) acc r' m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | rmw hacc _ hn hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl]
      at hacc
    cases hacc
    obtain ⟨-, -, rfl, rfl⟩ := pick4_stable hm.1
    cases hn with
    | arith hc₁ hk har _ =>
      cases hc₁ with
      | int _ _ hdst =>
        cases hdst
        simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
        have : intArith .add true 32 (convInt ctxA.L.target .int (intOfBytes true [255, 255, 255, 127])) 1 = none := by decide
        rw [this] at har; cases har
      | _ => contradiction
    | farith hk => cases hk

/-- **`x += 1` on an uninitialised `_Atomic int` is undefined**
(`AtomicUBSome.pickedRMW`): in the execution that picks `INT_MAX` the sum
overflows (C17 6.5p5, 6.5.16.2p3). -/
theorem add_picked_ub : AtomicUBSome ctxA addR uMem :=
  .pickedRMW ⟨.int 4 true, 4, uMem, 0, 0, maxBytes, accNV_aInt, rfl, rfl, .refl,
    .blk rfl rfl rfl (by decide) aligned_u, .mk rfl rfl rfl ⟨0, by decide, rfl⟩⟩
    ⟨rfl, .inl rfl⟩ add_picked_no_step

/-! ### `atomic_fetch_add`: a step for every pick -/

/-- `atomic_fetch_add(&x, 1)` on the `_Atomic int` at block 0. -/
abbrev fetchR : RExpr := rmwR fetchAddOp true 1

/-- The never-written object, placed at `o`. -/
abbrev uAt (o : Option Nat) : Block := { uBlk with addr := o }

/-- Its four bytes, picked as `a b c d`. -/
def picked (o : Option Nat) (xs : List (BitVec 8)) : Mem :=
  (mem1 (uAt o)).update 0 (Mem.setBytes (uAt o) 0 (Mem.fillUndef (Mem.getBytes (uAt o) 0 4) xs))

theorem picked_bytes (o : Option Nat) (a b c d : BitVec 8) :
    Mem.getBytes (Mem.setBytes (uAt o) 0 (Mem.fillUndef (Mem.getBytes (uAt o) 0 4) [a, b, c, d])) 0 4 =
      [a, b, c, d].map .int := rfl

/-- **`atomic_fetch_add` steps for every pick**: the bytes picked, in any
placement, read as their integer, and the sum computed in `unsigned int`
wraps (7.17.7.5p3). -/
theorem fetch_add_picked_steps (o : Option Nat) (a b c d : BitVec 8) :
    ∃ acc r' m', AtomicStep ctxA fetchR (picked o [a, b, c, d]) acc r' m' := by
  have hb : (picked o [a, b, c, d]).blocks 0 =
      some (Mem.setBytes (uAt o) 0 (Mem.fillUndef (Mem.getBytes (uAt o) 0 4) [a, b, c, d])) := by
    simp [picked, Mem.update]
  have hal : Mem.Aligned (picked o [a, b, c, d]) (.blk 0 0 .whole) 4 :=
    SemTestsR1.aligned_of _ 0 _ 0 4 hb (Nat.dvd_refl 4) (Nat.dvd_zero 4)
  have hres : (picked o [a, b, c, d]).Resolve ((picked o [a, b, c, d]).norm (.blk 0 0 .whole)) (Chunk.int 4 true).size 4 0 0 :=
    .blk hb rfl rfl (by simp [Mem.setBytes, uBlk, blk0, Chunk.size]) hal
  have hl : (picked o [a, b, c, d]).Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0
      ((picked o [a, b, c, d]).commit (.blk 0 0 .whole) true) (.int (intOfBytes true [a, b, c, d])) :=
    .mk hres hb (by
      show Mem.Decode _ _ (Mem.getBytes (Mem.setBytes (uAt o) 0
        (Mem.fillUndef (Mem.getBytes (uAt o) 0 4) [a, b, c, d])) 0 4) _ _
      rw [picked_bytes]
      exact .int (exposeFrags_ints _ _) (intBytes_ints _ _))
  refine ⟨_, _, _, AtomicStep.rmw (X := ctxA) (op := fetchAddOp) (obj := lv aIntTy) (old := true) (o := .seqCst)
    (f₁ := []) (y := .int 1) accNV_aInt (SemTestsOverflow.noConflict_nil_right _)
    (.arith (conv_int (.inr (.inr (.inr (.inr rfl)))) .int .uint _) rfl rfl
      (conv_int (.inr (.inr (.inr (.inl rfl)))) .uint .int _))
    ⟨.ofLoad hl (by simp),
      .mk (blk := Mem.setBytes (uAt o) 0 (Mem.fillUndef (Mem.getBytes (uAt o) 0 4) [a, b, c, d])) hres hb
        (Block.writableBytes_of_constFree rfl (by show uBlk.constFree = true; decide +kernel) _ _) rfl⟩⟩

/-- **So `atomic_fetch_add` on an uninitialised `_Atomic int` is not
undefined by a pick**: no rule of `AtomicUBSome` applies (the floating
one needs a floating computation type; `pickedRMW` has a step for every
pick, `fetch_add_picked_steps`). -/
theorem fetch_add_not_ub : ¬ AtomicUBSome ctxA fetchR uMem := by
  intro h
  cases h with
  | farithBack _ _ _ _ _ hf => simp [arithFltOf] at hf
  | pickedRMW hp _ hn =>
    obtain ⟨_, _, _, _, _, xs, hacc, -, hsz, hm, hres, hpk⟩ := hp
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl]
      at hacc
    cases hacc; cases hres
    obtain ⟨o, rfl⟩ := revealMore_one hm
    match xs, hsz with
    | [a, b, c, d], _ =>
      cases hpk with
      | mk hb _ _ _ =>
        simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
        exact hn (fetch_add_picked_steps o a b c d)

/-! ### Which reads `AtomicPick` picks

The picked rules take the bytes at the chunk the operation reads: a
`_Bool` object's (`Chunk.bool`) does not pick, so no load, exchange or
read-modify-write of an `_Atomic _Bool` is judged over picks; a
compare-exchange reads at `casChunk`, the representation's chunk
(`.int 1 false` for `_Bool`, since it compares representations,
7.17.7.4p3, NOTE p4), which picks. -/

/-- No `AtomicPick` of an `_Atomic _Bool` for an operation other than a
compare-exchange: its chunk does not pick (`Chunk.picks`). -/
theorem bool_no_atomic_pick {p : Ptr} {m m₁ : Mem} : ¬ AtomicPick ctxA aBoolTy false p m m₁ := by
  rintro ⟨c, al, _, _, _, _, hacc, hpc, -⟩
  rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) aBoolTy = some (.bool, 1) from rfl]
    at hacc
  cases hacc; simp [Chunk.picks, Chunk.wide] at hpc

/-- A compare-exchange of an `_Atomic _Bool` picks its byte, at
`casChunk .bool`: the never-written byte of `uMem` picked as `x`. -/
theorem bool_cas_atomic_pick (x : BitVec 8) : ∃ m₁, AtomicPick ctxA aBoolTy true (.blk 0 0 .whole) uMem m₁ :=
  ⟨_, .bool, 1, uMem, 0, 0, [x], rfl, rfl, rfl, .refl,
    .blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _), .mk rfl rfl rfl ⟨0, Nat.zero_lt_one, rfl⟩⟩

/-! ### Only an operation of the slice

GCC's `x += p` on an `_Atomic int` (`intPtrAdd`) is outside the slice
(`AtomicNodeIn`): it has no step for any bytes and is stuck, so the pick
does not make it undefined (`AtomicUBSome.pickedRMW` needs
`AtomicNodeIn`, as `RedUB.picked` needs `RedInSlice`). -/
theorem intPtrAdd_not_picked : ¬ AtomicUBSome ctxA (rmwR (.intPtrAdd 4 .pointerToInt) false 1) uMem := by
  intro h
  cases h with
  | pickedRMW _ hin _ => exact hin.2

end VerifiedCC.C.SemTestsAtomicPick
