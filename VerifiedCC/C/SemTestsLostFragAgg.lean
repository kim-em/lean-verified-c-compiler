/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsLostFrag
import VerifiedCC.C.SemTestsStructAbi
import VerifiedCC.C.OpaqueFacts

/-!
# Regression tests of the C semantics: a pointer's fragment copied by structure assignment

Definitions-only tests of two cases reached by a structure assignment
(`Red.loadAgg`, then `Red.assignAgg`) where `SemTestsLostFrag` reaches
them by `__builtin_memcpy` (docs/C-SEMANTICS.md, *Pointers through
bytes*, `c17-143` and `c17-144`; issue #514). A whole
read of a structure gives its abstract bytes, so a structure member that
overlays a pointer in a union is copied as the pointer's fragments, not
as integer bytes, and the copy's member reads as `SemTestsLostFrag`'s
copied character does.

The fixtures are `SemTestsLostFrag`'s: block 0, there `p`, is here the
union `u` (`union U { int *p; struct B b; }`, with `struct B { unsigned
char c; }`), holding the eight fragments of `&local`; block 1, there
`saved`, is here `out`, a `struct B`; block 2 is `local`.

* `agg_frag_copy` (`c17-143`, the first copy of a fragment byte): in
  `{ int local = 0; u.p = &local; before = u.b.c; out = u.b; } return
  out.c == before;`, the whole read of `u.b` while `local` lives gives
  `p`'s fragment 0, and the assignment stores it into `out`, giving
  `SemTestsLostFrag.lfCopied`. After the inner block's exit that is
  `lfDead`, where the read of `out.c` gives `0x34`, the byte `before`
  read, and nothing else (`SemTestsLostFrag.lost_frag_dead`), so the
  comparison gives 1, as in C17 (6.2.6.1p4, 6.5.16.1p2).
* `agg_frag_copy_dead` (`c17-144`, a copy out after the pointee dies):
  in `{ int local = 0; u.p = &local; } out = u.b; return out.c + 1 == 0;`,
  the same copy made once `local` is dead (`SemTestsLostFrag.ownDead`)
  stores the dead fragment into `out`, giving
  `SemTestsLostFrag.ownCopied`, where the read of `out.c` gives `0x34`,
  the byte of `local`'s address (`SemTestsLostFrag.own_copy_dead`), one
  of the unspecified bytes C17 allows (6.2.4p2, 6.2.6.1p5). Issue #514's
  reproducer copies a four-byte `struct D { unsigned n; }` after the
  death, whose wider load decodes its bytes as `SemTestsLostFrag.wide_dead`
  shows for a copy made while the pointee lived (no test here builds that
  load); the one-byte structure here reuses the character read's fixtures.

Each theorem builds the copy's two evaluated steps (`copy_steps`) and
then constrains every scalar read of the destination byte; the
constraint alone is conditional, and the read's existence is
`SemTestsLostFrag`'s (`lost_frag_dead`, `own_copy_dead`).

The reads are defined by C2 of #267's indeterminate-read fix
(docs/design/CHOICE-ORACLE.md, section 9).
-/

namespace VerifiedCC.C.SemTestsLostFragAgg

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T ctxA)
open VerifiedCC.C.SemTestsLostFrag
open VerifiedCC.C.SemTestsMemcpy (aligned_one)
open VerifiedCC.C.SemTestsStructAbi (laidOut_flat novol_flat)

/-- `struct B { unsigned char c; }`: one byte, no padding. -/
def bComp : Composite :=
  { tag := some "B", isUnion := false,
    members := #[{ name := some "c", type := ucQT, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def bTy : QualType := .mk (.composite 0) {} none

def P : Program where
  target := "x86_64-linux"
  composites := #[bComp]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

def X : Ctx := { L := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P] }, act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none } }

/-- `u.b` as an lvalue (a synthetic designator: its location is given). -/
def ubL : Ast.Expr := .mk (.var (.local "u")) bTy .lvalue default

/-- `out` as an lvalue. -/
def outL : Ast.Expr := .mk (.var (.local "out")) bTy .lvalue default

/-- The whole read of `u.b`, its designator evaluated to `u`'s byte 0. -/
def readUB : RExpr := .op (.conv .lvalue ubL false false []) bTy [.loc (.blk 0 0 .whole) []]

/-- The read's footprint. -/
def readFp : Footprint := [] ++ aggBits 0 0 1 ++ aggTouches false 0 0 1

/-- `out = u.b`, its operands evaluated: `out` is block 1, the value the
read's. -/
def assignR (v : List AByte) : RExpr :=
  .op (.assign outL (.mk (.conv .lvalue ubL false false []) bTy .rvalue default)) bTy
    [.loc (.blk 1 0 .whole) [], .val (.agg v) readFp]

theorem b_novol : ¬ VolIn (X.L.comps X.act.unit) bTy := novol_flat (d := bComp) rfl rfl rfl rfl

theorem b_nopad (i : Nat) : ¬ PadAt T #[bComp] #[] (.composite 0) i := by
  intro h
  cases h with
  | comp hd hlt _ hp =>
    cases hd
    have hlt' : i < 1 := hlt
    have := hp { name := some "c", type := ucQT, offset := 0, align := 1 } (by simp [bComp])
      ⟨Nat.zero_le _, fun s hs => by
        rw [show layoutSize T #[bComp] #[] ucQT.ty = some 1 from rfl] at hs; cases hs; dsimp only; omega⟩
    cases this

/-- The one copy step from `m`: the read of `u.b` gives `p`'s fragment
0 and nothing else changes; the assignment stores it into `out`. -/
theorem copy_steps (m : Mem) (hp : m.blocks 0 = some pBlk) (hs : m.blocks 1 = some savedBlk) :
    Red X readUB m (.val (.agg [.frag (.blk 2 0 .whole) 0]) readFp) m ∧
      Red X (assignR [.frag (.blk 2 0 .whole) 0]) m
        (.val (.agg [.frag (.blk 2 0 .whole) 0]) ([] ++ readFp ++ aggBitWrites 1 0 1 ++ aggTouches true 1 0 1))
        (m.update 1 (Mem.setBytes savedBlk 0 (Mem.getBytes pBlk 0 1))) := by
  have hr1 : rootedLv ubL = true := rfl
  have hr2 : rootedLv outL = true := rfl
  refine ⟨?_, ?_⟩
  · have := Red.loadAgg (X := X) (e := ubL) (cst := false) (fe := false) (rp := []) (ty := bTy) (p := .blk 0 0 .whole) (fp := [])
      (c := 0) (n := 1) (al := 1) rfl b_novol rfl rfl rfl
      (.mk (.blk hp rfl rfl (by decide) (aligned_one _ _)) hp) (fun _ _ ⟨_, hx, _⟩ => by cases hx)
    simpa [readUB, readFp, Mem.getBytes, pBlk, objN, Mem.commit, aggTouchesAt_of_rooted hr1,
      aggBitsAt_of_rooted_read hr1] using this
  · have hst := Red.assignAgg (X := X) (l := outL) (r := .mk (.conv .lvalue ubL false false []) bTy .rvalue default)
      (ty := bTy) (p := .blk 1 0 .whole) (bs := [.frag (.blk 2 0 .whole) 0]) (bs' := [.frag (.blk 2 0 .whole) 0]) (f₁ := []) (f₂ := readFp)
      (c := 0) (n := 1) (al := 1) rfl b_novol rfl rfl rfl (VerifiedCC.C.SemTestsR1.noConflict_nil_left _)
      ⟨laidOut_flat rfl rfl, rfl, fun i _ _ h1 h2 => .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm,
        fun h => absurd h (b_nopad i)⟩⟩
      (.mk (.blk hs rfl rfl (by decide) (aligned_one _ _)) hs (by writable_bytes) rfl)
      (by
        intro t _ ⟨x, hx, hw, _⟩
        simp [readFp, aggTouches, aggBits, aggTouchesAt, aggBitsAt] at hx
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hw)
      (fun ⟨off', h, _⟩ => by simp [readFp, aggTouches, aggBits, Footprint.base] at h)
    simpa [assignR, Mem.getBytes, pBlk, objN, Mem.commit, aggTouchesAt_of_rooted hr2,
      aggBitsAt_of_rooted_write hr2] using hst

/-- **The first copy of a fragment byte** (`c17-143`): `out = u.b` while
`local` lives reads `p`'s fragment 0 and stores it into `out`, giving
`lfCopied`, `lost_frag_copy`'s memory, whose scope exit gives `lfDead`,
where the read of `out.c` gives `0x34`, with the read of `out` as its
footprint, and nothing else (`lost_frag_dead`). The fixture's scope
exit (`lfDead`) also ends `u`'s block, a simplification: the example's
`u` outlives `local`, and the read concerns only `out`. -/
theorem agg_frag_copy :
    Red X readUB lfMem (.val (.agg [.frag (.blk 2 0 .whole) 0]) readFp) lfMem ∧
      Red X (assignR [.frag (.blk 2 0 .whole) 0]) lfMem
        (.val (.agg [.frag (.blk 2 0 .whole) 0]) ([] ++ readFp ++ aggBitWrites 1 0 1 ++ aggTouches true 1 0 1)) lfCopied ∧
      lfDead = lfCopied.freeAll innerBlocks ∧
      ∀ r m', Red ctxA loadR lfDead r m' → m' = lfDead ∧ r = .val (.int 0x34) [savedTouch] :=
  ⟨(copy_steps lfMem rfl rfl).1, (copy_steps lfMem rfl rfl).2, rfl, lost_frag_dead.2⟩

/-- **A copy out after the pointee dies** (`c17-144`): `out = u.b` once
`local` is dead reads `p`'s dead fragment 0 and stores it into `out`,
giving `ownCopied`, where the read of `out.c` gives `0x34`, the byte of
`local`'s address, and nothing else (`own_copy_dead`). -/
theorem agg_frag_copy_dead :
    Red X readUB ownDead (.val (.agg [.frag (.blk 2 0 .whole) 0]) readFp) ownDead ∧
      Red X (assignR [.frag (.blk 2 0 .whole) 0]) ownDead
        (.val (.agg [.frag (.blk 2 0 .whole) 0]) ([] ++ readFp ++ aggBitWrites 1 0 1 ++ aggTouches true 1 0 1)) ownCopied ∧
      ∀ r m', Red ctxA loadR ownCopied r m' → m' = ownCopied ∧ ∃ fp, r = .val (.int 0x34) fp :=
  ⟨(copy_steps ownDead rfl rfl).1, (copy_steps ownDead rfl rfl).2, own_copy_dead.2.2.2.2⟩

end VerifiedCC.C.SemTestsLostFragAgg
