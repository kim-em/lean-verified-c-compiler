/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.BfSafeWit
import VerifiedCC.Proof.Lower.BfHeadTests

/-!
# Fixtures of the premises at `bf := true`

docs/design/BITFIELDS.md, BF-4b-iv-c-2. `BfSafe.lean`'s volatile premise
at a memory holding a `struct S1` object with bit-fields and no volatile
part (`memB`, BfHeadTests): no object of a volatile type
(`NoVolObjs`), so every bit-field access through any designator meets
`BfVolCond`, and `BfVolAt` holds at every expression state over it
(`bfVolCond_of_noVolObjs`). A `volatile struct S1` object (`memVS`) is no
such memory: the witness does not apply, and the access's bytes do hit a
volatile bit (`volHitVS`). An unrelated volatile object beside a
nonvolatile `struct S1` does not falsify the condition (`bfVolCond_V`).
-/

namespace VerifiedCC.Proof.Lower.BfSafeTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR
open VerifiedCC.C.SemTestsBitfields (memB blkB)
open VerifiedCC.Proof.Lower.BfHeadTests (volFree_B memVS blkVS volHitVS mV q0 noVol_V resolve0 vBlk load_volNeighbour)
open VerifiedCC.C.SemTestsBitfields (X sE gccS1)

/-- The `struct S1` object has no volatile byte. -/
theorem noVolatile_B (bs : List Nat) (w : Bool) {b : C.BlockId} {blk : C.Block} (hb : (memB bs w).blocks b = some blk)
    (j k : Nat) : ¬ blk.VolatileAt j k := by
  simp only [memB, VerifiedCC.C.SemTests.mem1] at hb
  split at hb
  · cases hb; exact C.Block.not_volatileAt_of_volFree (volFree_B bs w) j k
  · cases hb

/-- **No object of a volatile type** in `memB`. -/
theorem noVolObjs_B (bs : List Nat) (w : Bool) : NoVolObjs (memB bs w) := by
  intro b blk O hb hO
  simp only [memB, VerifiedCC.C.SemTests.mem1] at hb
  split at hb
  · cases hb; cases w <;> (cases hO; decide)
  · cases hb

theorem volDeclOK_B (bs : List Nat) (w : Bool) : VolDeclOK (memB bs w) :=
  fun _ _ _ hb _ => .inl (noVolatile_B bs w hb)

theorem volSyms_B (L : C.Linked) (bs : List Nat) (w : Bool) : VolSyms L (memB bs w) :=
  fun _ _ hb ⟨j, k, hv⟩ => absurd hv (noVolatile_B bs w hb j k)

/-- **The volatile condition at `memB`**: of every bit-field access, by
`bfVolCond_of_noVolObjs`. -/
theorem bfVolCond_B (L : C.Linked) (a : C.Act) (bs : List Nat) (w : Bool) (x : Ast.Expr) (c i : Nat) (k : C.RExpr) :
    BfVolCond L a (memB bs w) x c i k :=
  bfVolCond_of_noVolObjs (volDeclOK_B bs w) (volSyms_B L bs w) (noVolObjs_B bs w)

/-- `BfVolAt` at every expression state over `memB`. -/
example (L : C.Linked) (bs : List Nat) (w : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act)
    (stk : List C.Frame) : BfVolAt L (.expr e c k a stk (memB bs w)) :=
  fun _ _ _ x c' i _ k₀ _ _ _ => bfVolCond_B L a bs w x c' i k₀

/-- **A `volatile struct S1` object is of a volatile type**, so the
witness does not cover it; there the access's bytes hit a volatile bit
(`volHitVS`), the access touches the volatile object (`touchVS`), and
C has the settled store undefined (`store_stuck`). -/
theorem not_noVolObjs_VS : ¬ NoVolObjs memVS := by
  intro h
  have := h 0 blkVS _ rfl rfl
  revert this; decide

example : ¬ NoVolHit memVS 0 (0 + C.bfCoverOff VerifiedCC.C.SemTestsBitfields.bfA) (C.bfCoverLen VerifiedCC.C.SemTestsBitfields.bfA) := volHitVS

/-- **An unrelated volatile object does not falsify the condition**
(Codex r1 on iv-c-2): `mV` holds the `struct S1` object `s` at block 0
and a `volatile int` at block 1 (`load_volNeighbour`: its bytes are
volatile). The access `s.a` through its own pointer (the operand
`.loc q0 []`, a settled designator, steps nowhere) meets `BfVolCond`:
only the pointers the operand settles to are asked, and `q0` resolves to
`s`'s nonvolatile bytes, not to the volatile block. -/
theorem bfVolCond_V : BfVolCond X.L X.act (mV gccS1) sE 0 0 (.loc q0 []) := by
  intro q fp bo b o hs hat
  cases hs with
  | refl =>
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; obtain ⟨rfl, rfl⟩ := resolve0 hr
    exact .inl (noVol_V _ _ _)
  | step h _ => obtain ⟨r, r', hp, -, hr⟩ := h; cases hp; cases hr

/-- The volatile neighbour's bytes are volatile, so a condition over
every placement C resolves (any pointer) would fail at block 1. -/
example : (mV gccS1).blocks 1 = some vBlk ∧ vBlk.VolBits 0 4 (fun _ => 255) :=
  ⟨load_volNeighbour.1, load_volNeighbour.2.1⟩

end VerifiedCC.Proof.Lower.BfSafeTests
