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
part (`memB`, SemTestsBitfields): no object of a volatile type
(`NoVolObjs`), so every bit-field access through any designator meets
`BfVolCond`, and `BfVolAt` holds at every expression state over it
(`bfVolCond_of_noVolObjs`). A `volatile struct S1` object (`memVS`) is no
such memory: the witness does not apply, and the access's bytes do hit a
volatile bit (`volHitVS`). An unrelated volatile object beside a
nonvolatile `struct S1` does not falsify the condition, though it does
one over every placement (`allPtr_fails_N`, `bfVolCond_N`).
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

/-- **The access `s.a` beside a volatile object meets the condition**:
`mV` holds the `struct S1` object `s` at block 0 and a `volatile int` at
block 1 (`load_volNeighbour`: its bytes are volatile). Through its own
pointer (the operand `.loc q0 []`, a settled designator, steps nowhere)
the access meets `BfVolCond`: `q0` resolves to `s`'s nonvolatile bytes.
(Block 1 is too short for `S1`, so no `C.BFAt` resolves there; this
fixture does not separate the condition from one over every pointer:
`allPtr_fails_N` and `bfVolCond_N` do.) -/
theorem bfVolCond_V : BfVolCond X.L X.act (mV gccS1) sE 0 0 (.loc q0 []) := by
  intro q fp bo b o hs hat
  cases hs with
  | refl =>
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; obtain ⟨rfl, rfl⟩ := resolve0 hr
    exact .inl (noVol_V _ _ _)
  | step h _ => obtain ⟨r, r', hp, -, hr⟩ := h; cases hp; cases hr

/-- The volatile neighbour's bytes are volatile. -/
example : (mV gccS1).blocks 1 = some vBlk ∧ vBlk.VolBits 0 4 (fun _ => 255) :=
  ⟨load_volNeighbour.1, load_volNeighbour.2.1⟩

/-! ### An unrelated volatile object the access cannot reach

Codex r1's P2 on iv-c-2: a condition over every placement C resolves
(any pointer, not only those the designator's operand settles to)
excludes an ordinary access. `mN` holds the nonvolatile `struct S1`
object `s` at block 0 and, at block 1, a 16-byte object of `struct S1'`
(`s1Vol`, member `a` volatile). `s.b` (member 1, `bfB`, bits 3–7 of
byte 0) resolves at block 1 too; there the covering byte has a volatile
bit (of `a`), so `NoVolHit` fails, and no volatile bit lies under `b`'s
mask, so `C.BFTouch` fails: the all-pointer condition fails
(`allPtr_fails_N`), while `BfVolCond` at the access's own operand holds
(`bfVolCond_N`). -/

def blkN : C.Block := { blkB VerifiedCC.C.SemTestsBitfields.gccS1 with ty := X.L.declTy 0 (.mk (.composite 1) {} none) }

def mN : C.Mem :=
  { memB VerifiedCC.C.SemTestsBitfields.gccS1 with
    blocks := fun b => if b = 0 then some (blkB VerifiedCC.C.SemTestsBitfields.gccS1) else if b = 1 then some blkN else none,
    next := 2 }

def q1 : C.Ptr := .blk 1 0 .whole

/-- The condition over every placement C resolves, as before r1's fix. -/
def AllPtrCond (L : C.Linked) (a : C.Act) (m : C.Mem) (x : Ast.Expr) (c i : Nat) : Prop :=
  ∀ q bo b o, C.BFAt (L.comps a.unit) m c i q bo b o →
    IR.NoVolHit m b (o + C.bfCoverOff bo) (C.bfCoverLen bo) ∨
      ∃ blk, m.blocks b = some blk ∧ C.BFTouch ⟨L, a⟩ x c i blk bo o

theorem bfAtN₁ : C.BFAt (X.L.comps X.act.unit) mN 0 1 q1 VerifiedCC.C.SemTestsBitfields.bfB 1 0 :=
  ⟨VerifiedCC.C.SemTestsBitfields.s1Members[1]!, 16, .uint, rfl, rfl, rfl, rfl,
    .blk rfl rfl rfl (by simp [blkN, blkB, VerifiedCC.C.SemTests.blk0]) (fun _ _ => Nat.mod_one _)⟩

theorem allPtr_fails_N : ¬ AllPtrCond X.L X.act mN sE 0 1 := by
  intro h
  rcases h q1 _ 1 0 bfAtN₁ with hnv | ⟨blk, hb, ht⟩
  · exact hnv blkN rfl (C.Block.volBits_255 0 (by decide) (by decide) (by decide +kernel))
  · simp only [mN, show (1 : C.BlockId) ≠ 0 from by decide, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    have hn : C.namedObj X sE = none := by decide
    simp only [C.BFTouch, C.VolTouch, Option.bind_some, hn] at ht
    exact C.Block.not_volBits_of_noVolBitsB (by decide +kernel) ht

theorem noVol_N (off n : Nat) : NoVolHit mN 0 off n :=
  NoVolHit.of_none fun blk h j k => by
    simp only [mN, ↓reduceIte, Option.some.injEq] at h; subst h
    exact C.Block.not_volatileAt_of_volFree (volFree_B _ true) j k

theorem bfVolCond_N : BfVolCond X.L X.act mN sE 0 1 (.loc q0 []) := by
  intro q fp bo b o hs hat
  cases hs with
  | refl =>
    obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; obtain ⟨rfl, rfl⟩ := resolve0 hr
    exact .inl (noVol_N _ _)
  | step h _ => obtain ⟨r, r', hp, -, hr⟩ := h; cases hp; cases hr

end VerifiedCC.Proof.Lower.BfSafeTests
