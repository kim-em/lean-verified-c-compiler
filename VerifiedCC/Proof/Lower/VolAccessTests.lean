/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStuck
import VerifiedCC.Proof.Lower.ExprMemcpy
import VerifiedCC.C.SemTestsVolatile

/-!
# Tests of the access-level volatility facts on memories with volatile bytes

Concrete memories with a volatile byte, for the facts of `VolAccess.lean`
and the stuck paths of the lowering's proof that use them. Block 0 is the
volatile `int v[2]` of `SemTestsVolatile` (all 8 bytes volatile, `7` at
offset 4); block 1, in `mem2`, a plain `int[2]` of the same bytes.

- **A volatile byte in an unrelated block**: `mem2` has one, so the old
  no-volatile-byte invariant fails of it, yet block 1 has none
  (`LocalNoVol`), and the lowered ordinary load from block 1 steps, its
  `NoVolHit` premise given by `LocalNoVol.hit`; the fact is kept through
  C's load, as a combined operation carries it from its read to its write
  (`VolKeep.loadV`).
- **A cast-away-`volatile` access stuck only on the hit**: `*(int *)&v`
  (`SemTestsVolatile.nload`) resolves, is an ordinary access
  (`OrdAccess.scalar`) hitting a volatile byte, and its lowered load is
  stuck, while the same load steps once block 0's bytes are not volatile
  (`memN`). C's redex has a `Red` step (`vol_obj_nonvol_read_steps`), so
  `step_load_stuck` can only conclude through `RedUB`: from the location,
  and after catching up on the operand `*(int *)p` (`Red.deref`), the
  access-level fact carried along C's steps (`VolAccAt.star`).
- **A positive copy stuck on either operand's hit**: the lowered `copy`
  of 4 bytes from block 1 into block 0, and from block 0 into block 1, is
  stuck, and `copy_vals`'s no-step branch gives `Wrongs`.
- **A zero-length copy needs no witness**: `memcpy` of 0 bytes is no
  `OrdAccess` at all, and its lowered `copy` steps with both pointers at
  block 0's volatile bytes.

The access-level fact `VolAccAt` itself stays a hypothesis of the
examples that use it: proving it of a concrete expression means
following every `RStar` path from it, through `Red`'s rules (`defer`'s
pending stores included) and `Plug`'s positions, which no lemma inverts
today. Its instances here hold (each redex is undefined, or has no
`OrdAccess`, and steps to a value), but that is not proved.
-/

namespace VerifiedCC.Proof.Lower.VolAccessTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Lower
open VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.SemTestsVolatile (L T intTy lv rv seven vI2 blk mem resolve4 decode7 exposeInts nload memN
  vol_obj_nonvol_read_ub vol_obj_nonvol_read_steps)

/-- A context with no symbols or slots. -/
def G : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- Block 1 of `mem2`: block 0's bytes, not volatile, a plain `int[2]`
revealed at 32. -/
def plainB : Block := { blk 8 seven vI2 with volatile := [], ty := SemTests.fxInts 2, addr := some 32 }

/-- Block 0 volatile (`volatile int v[2]`, at 16), block 1 plain (at 32). -/
def mem2 : Mem :=
  { mem 8 seven vI2 with
    blocks := fun b => if b = 0 then some (blk 8 seven vI2) else if b = 1 then some plainB else none, next := 2 }

theorem aligned_at {m : Mem} {b : BlockId} {bk : Block} {off al a : Nat} (hb : m.blocks b = some bk)
    (ha : bk.addr = some a) (hal : (a + off) % al = 0) : m.Aligned (.blk b off) al := fun _ hc => by
  simp only [Mem.locOf, SemTestsVolatile.placed hb ha hc.1]; exact hal

/-! ### A volatile byte in an unrelated block -/

/-- `mem2` has a volatile byte, in block 0: the invariant that no block
has one (`InvAt.novol`) fails of it. -/
theorem mem2_volatile : ¬ ∀ b blk, mem2.blocks b = some blk → blk.volatile = [] :=
  fun h => by have := h 0 _ rfl; simp [SemTestsVolatile.blk] at this

/-- Block 1 has none. -/
theorem mem2_local : LocalNoVol mem2 1 := fun blk h => by
  simp only [mem2, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at h; subst h; rfl

theorem mem2_hit0 : ¬ IR.NoVolHit mem2 0 4 4 :=
  fun h => h _ rfl ⟨by decide, (0, 8), List.mem_singleton_self _, by decide, by decide, by decide⟩

/-- Temporary 1 holds `p`, temporary 2 `q`. -/
abbrev ρpq (p q : Ptr) : Cfg.Temps := (Cfg.Temps.init.set ⟨.ptr, ⟨1⟩⟩ (.ptr p)).set ⟨.ptr, ⟨2⟩⟩ (.ptr q)

theorem plain_load : mem2.Load (.int 4 true) 4 (.blk 1 4) 1 4 mem2 (.int 7) :=
  .mk (.blk rfl rfl rfl (by decide) (aligned_at (b := 1) rfl rfl (by decide))) rfl
    (.int (exposeInts _ [7, 0, 0, 0]) rfl)

/-- **The ordinary load from block 1 steps**, reading `7`, its
`NoVolHit` premise given by `LocalNoVol`, block 0's volatile bytes
notwithstanding. -/
theorem lc_load_unrelated_block :
    InstrStep G (ρpq (.blk 1 4) (.blk 1 4)) (.load (t := .cint) ⟨3⟩ (.temp ⟨1⟩) 4 .plain) mem2
      ((ρpq (.blk 1 4) (.blk 1 4)).set ⟨.cint, ⟨3⟩⟩ (.int 7)) mem2 :=
  .load (q := .blk 1 4) (by decide) plain_load (mem2_local.hit 4 4)

/-- **The fact is kept through C's load**, as a combined operation's
store uses its load's witness (`MidHAt.step`, `compStage_stuck`). -/
example : IR.NoVolHit mem2 1 4 4 :=
  (mem2_local.hit 4 4).keep (VolKeep.loadV (.other (fun _ h => by cases h) plain_load))

/-! ### A cast-away-`volatile` access stuck only on the hit -/

/-- `*(int *)&v` is an ordinary access of block 0's bytes `[4, 8)`. -/
theorem nload_ord (a : Act) : OrdAccess ⟨L, a⟩ nload (mem 8 seven vI2) 0 4 4 :=
  .scalar (c := .int 4 true) (al := 4) rfl rfl rfl (resolve4 (Nat.le_refl _)) (by vslice)

/-- It hits a volatile byte. -/
theorem nload_hits : ¬ IR.NoVolHit (mem 8 seven vI2) 0 4 4 :=
  fun h => h _ rfl ⟨by decide, (0, 8), List.mem_singleton_self _, by decide, by decide, by decide⟩

/-- Its lowered load, of temporary 1's `&v[1]`, is stuck ... -/
theorem lc_nload_stuck :
    ¬ ∃ ρ' m', InstrStep G (ρpq (.blk 0 4) (.blk 0 4)) (.load (t := .cint) ⟨3⟩ (.temp ⟨1⟩) 4 (readKind T intTy))
      (mem 8 seven vI2) ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval G (ρpq (.blk 0 4) (.blk 0 4)) = some (.ptr (.blk 0 4)) := by decide
    rw [hq] at he; cases he
    cases hl with
    | mk hr _ _ => cases hr; exact nload_hits hnv

/-- ... only on the hit: in `memN`, the same bytes not volatile, it
steps, reading `7`. -/
theorem lc_nload_memN_steps :
    InstrStep G (ρpq (.blk 0 4) (.blk 0 4)) (.load (t := .cint) ⟨3⟩ (.temp ⟨1⟩) 4 (readKind T intTy)) memN
      ((ρpq (.blk 0 4) (.blk 0 4)).set ⟨.cint, ⟨3⟩⟩ (.int 7)) memN :=
  .load (q := .blk 0 4) (by decide)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_at (b := 0) rfl rfl (by decide))) rfl
      (.int (exposeInts _ [7, 0, 0, 0]) rfl))
    (LocalNoVol.hit (b := 0) (fun blk h => by simp only [memN, ↓reduceIte, Option.some.injEq] at h; subst h; rfl) 4 4)

/-- **The access-level fact makes the hit undefined**: as `vol_obj_nonvol_read_ub`
says it is. -/
example (a : Act) (hva : VolAccAt L a nload (mem 8 seven vI2)) : RedUB ⟨L, a⟩ nload (mem 8 seven vI2) :=
  Classical.byContradiction fun hu => nload_hits (hva.here (nload_ord a) hu)

/-- **The stuck load goes wrong, at the location**: C's redex has a
`Red` step (`vol_obj_nonvol_read_steps`), so `step_load_stuck` takes its
`RedUB` arm. -/
example (a : Act) (hva : VolAccAt L a nload (mem 8 seven vI2)) : Wrongs L a nload (mem 8 seven vI2) :=
  step_load_stuck (e := lv intTy) (G := G) (ρ := ρpq (.blk 0 4) (.blk 0 4)) (pa := .temp ⟨1⟩) rfl rfl (.inl rfl)
    (.inl ⟨_, _, .refl, by decide⟩) lc_nload_stuck hva

/-- `*(int *)p`, `p` evaluated to `&v[1]`: a designator operand still to
step to its location (`Red.deref`). -/
def derefK : RExpr := .op (.deref (rv (.mk (.pointer intTy) {} none)) false) intTy [.val (.ptr (.blk 0 4)) []]

/-- **The stuck load goes wrong, after the operand's catch-up**: the
fact is carried along C's step to the location (`Wrongs.op1Ls`,
`VolAccAt.star`). -/
example (a : Act) (hva : VolAccAt L a (.op (.conv .lvalue (lv intTy) false false) intTy [derefK]) (mem 8 seven vI2)) :
    Wrongs L a (.op (.conv .lvalue (lv intTy) false false) intTy [derefK]) (mem 8 seven vI2) :=
  step_load_stuck (e := lv intTy) (G := G) (ρ := ρpq (.blk 0 4) (.blk 0 4)) (pa := .temp ⟨1⟩) rfl rfl (.inl rfl)
    (.inl ⟨_, _, .single (.red .deref), by decide⟩)
    lc_nload_stuck hva

/-! ### A positive copy stuck on either operand's hit -/

/-- `__builtin_memcpy(d, s, n)`, its operands evaluated. -/
def cpR (d s : Ptr) (n : Int) : RExpr :=
  .op (.builtin .memcpy ⟨[rv intTy, rv intTy, rv intTy]⟩ "__builtin_memcpy" false) intTy
    [.val (.ptr d) [], .val (.ptr s) [], .val (.int n) []]

theorem copyLen4 : (BitVec.ofInt 64 4).toNat = 4 := by decide

/-- The lowered copy of 4 bytes from temporary 2's `q` into temporary
1's `p`, one of them at block 0's volatile bytes, is stuck. -/
theorem lc_copy_stuck {p q : Ptr} (hpq : p = .blk 0 4 ∧ q = .blk 1 4 ∨ p = .blk 1 4 ∧ q = .blk 0 4) :
    ¬ ∃ ρ' m', InstrStep G (ρpq p q) (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 4) mem2 ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | copy _ hd hs hRd hRs _ _ _ _ hnd hns =>
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval G (ρpq (.blk 0 4) (.blk 1 4)) = some (.ptr (.blk 0 4)) := by decide
      rw [hq] at hd; cases hd; cases hRd; exact mem2_hit0 hnd
    · have hq : (Expr.temp (t := .ptr) ⟨2⟩).eval G (ρpq (.blk 1 4) (.blk 0 4)) = some (.ptr (.blk 0 4)) := by decide
      rw [hq] at hs; cases hs; cases hRs; exact mem2_hit0 hns

/-- **A copy into the volatile bytes goes wrong** (`copy_vals`'s no-step
branch, through the destination's access). -/
example (a : Act) (X : ECtx) (hva : VolAccAt L a (cpR (.blk 0 4) (.blk 1 4) 4) mem2) :
    Wrongs L a (cpR (.blk 0 4) (.blk 1 4) 4) mem2 :=
  (copy_vals (X := X) (fl := false) (n := 0) (n₁ := 3) (pd := .temp ⟨1⟩) (ps := .temp ⟨2⟩) (G := G)
    (ρ := ρpq (.blk 0 4) (.blk 1 4)) (by decide) (by decide) (.temp (by decide)) (by omega) (by decide) (by decide)
    hva).2 ⟨rfl, by rw [copyLen4]; exact lc_copy_stuck (.inl ⟨rfl, rfl⟩)⟩

/-- **A copy from the volatile bytes goes wrong** (through the source's
access). -/
example (a : Act) (X : ECtx) (hva : VolAccAt L a (cpR (.blk 1 4) (.blk 0 4) 4) mem2) :
    Wrongs L a (cpR (.blk 1 4) (.blk 0 4) 4) mem2 :=
  (copy_vals (X := X) (fl := false) (n := 0) (n₁ := 3) (pd := .temp ⟨1⟩) (ps := .temp ⟨2⟩) (G := G)
    (ρ := ρpq (.blk 1 4) (.blk 0 4)) (by decide) (by decide) (.temp (by decide)) (by omega) (by decide) (by decide)
    hva).2 ⟨rfl, by rw [copyLen4]; exact lc_copy_stuck (.inr ⟨rfl, rfl⟩)⟩

/-! ### A zero-length copy needs no witness -/

/-- **`memcpy` of 0 bytes is no ordinary access**, whatever its
pointers: `VolAccAt` asks nothing of it. -/
theorem cpR_zero_no_access (X : C.Ctx) (d s : Ptr) (m : Mem) (b off n : Nat) : ¬ OrdAccess X (cpR d s 0) m b off n := by
  intro h
  cases h <;> simp_all [cpR, C.accessed]

/-- **Its lowered copy steps with both pointers at volatile bytes**: the
zero-length `copy` (`InstrStep.copyZero`) checks the pointers' validity
only, no `NoVolHit`. -/
theorem lc_copy_zero_volatile :
    InstrStep G (ρpq (.blk 0 4) (.blk 0 4)) (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 0) mem2 (ρpq (.blk 0 4) (.blk 0 4)) mem2 :=
  .copyZero (pd := .blk 0 4) (ps := .blk 0 4) (by decide) (by decide) (.blk ⟨.blk rfl rfl rfl (by decide), _, rfl, rfl⟩) (.blk (.blk rfl rfl rfl (by decide)))

end VerifiedCC.Proof.Lower.VolAccessTests
