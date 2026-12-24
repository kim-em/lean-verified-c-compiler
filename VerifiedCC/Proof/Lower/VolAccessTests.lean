/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStuck
import VerifiedCC.Proof.Lower.ExprMemcpy
import VerifiedCC.Proof.Lower.InitString
import VerifiedCC.Proof.Lower.ExprInit
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsVolCases
import VerifiedCC.C.SemTestsLostFrag
import VerifiedCC.C.SemTestsVolBits
import VerifiedCC.Proof.Lower.ExprOverflow
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Proof.Lower.DesigAcc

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
- **The initialisations of a local, beside a volatile global**: the
  scalar initialisation, the zero fill and the string initialisation of
  block 1 in `mem2` run, their `NoVolHit` premises from `LocalNoVol`.
- **A cast-away-`volatile` access stuck only on the hit**: `*(int *)&v[1]`
  (`SemTestsVolatile.nload`) resolves, is an ordinary access
  (`OrdAccess.scalar`) hitting a volatile byte, and its lowered load is
  stuck, while the same load steps once block 0's bytes are not volatile
  (`memN`). C's redex has a `Red` step (`vol_obj_nonvol_read_steps`), so
  `step_load_stuck` can only conclude through `RedUB`: from the location,
  and after catching up on the operand `*(int *)p` (`Red.deref`), the
  access-level fact carried along C's steps (`VolAccAt.star`). The store
  `*(int *)&v[1] = 1` likewise, through `step_assign_stuck`.
- **The overflow builtin's store, beside a hit**: the access-level part
  of `ovf_tail`'s stuck branch (`OrdAccess.scalar` of the result store,
  `Red.overflow`'s step, `RedUB`).
- **A structure copy, from or into a volatile structure**: the lowered
  `copy` of a padding-free `struct a` between a volatile and a plain
  block is stuck, either way, and `copy_aggLocs` gives `Wrongs` through
  its source's or its destination's `RedUB` branch. C's whole read of
  the volatile block steps (`red_aLoad`); so does its store into it of
  the plain block's read, with that read's footprint, in the memory after
  it (`red_aLoadPlain`, `red_aStore`); both are undefined (`aAcc_ub`).
- **A positive copy stuck on either operand's hit**: the lowered `copy`
  of 4 bytes from block 1 into block 0, and from block 0 into block 1, is
  stuck, and `copy_vals`'s no-step branch gives `Wrongs`; C's
  `Red.memcpy` steps in both directions.
- **A zero-length copy needs no witness**: `memcpy` of 0 bytes is no
  `OrdAccess` at all, its lowered `copy` steps with both pointers at
  block 0's volatile bytes (checking `ZeroArg` and `ZeroDst` only), as
  does C's `Red.memcpyZero`; on that step, `copy_vals` gives, of a redex
  that is not undefined, C's steps with the memory unchanged to a match
  of temporary 1, the destination pointer.
- **The witness carried across a block update**: a character read that
  picks an indeterminate byte writes it back; the read's `NoVolHit`,
  kept into the changed memory (`VolKeep.loadV`), lets the write step.

The access-level fact `VolAccAt` itself stays a hypothesis of the
examples that use it: proving it of a concrete expression means
following every `RStar` path from it, through `Red`'s rules (`defer`'s
pending stores included) and `Plug`'s positions, which no lemma inverts
today. Where an example's redex hits a volatile byte, the redex is
undefined (`vol_obj_nonvol_read_ub`, `nstore_ub`, `ovfR_ub`,
`aAcc_ub`), so `VolAccAt`'s premise `¬ RedUB` fails
there; where it reads a plain block or copies nothing, it has no
volatile hit (`LocalNoVol`) or no `OrdAccess` (`cpR_zero_no_access`).
Its other reachable redexes, after the first step, are not examined.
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
def plainB : Block := { blk 8 seven vI2 with ty := SemTests.fxInts 2, addr := some 32 }

/-- Block 0 volatile (`volatile int v[2]`, at 16), block 1 plain (at 32). -/
def mem2 : Mem :=
  { mem 8 seven vI2 with
    blocks := fun b => if b = 0 then some (blk 8 seven vI2) else if b = 1 then some plainB else none, next := 2 }

theorem aligned_at {m : Mem} {b : BlockId} {bk : Block} {off al a : Nat} (hb : m.blocks b = some bk)
    (ha : bk.addr = some a) (hal : (a + off) % al = 0) : m.Aligned (.blk b off .whole) al := fun _ hc => by
  simp only [Ptr.loc, Mem.locOf, SemTestsVolatile.placed hb ha hc.1]; exact hal

/-- Three empty footprints do not conflict. -/
theorem noConflict_nil3 : NoConflict [([] : Footprint), [], []] := by
  intro i j f g _ hf _ ⟨x, hx, _⟩
  rcases i with _ | _ | _ | i <;> simp at hf <;> subst hf <;> simp at hx

/-! ### A volatile byte in an unrelated block -/

/-- `mem2` has a volatile byte, in block 0: the former invariant that no
block has one (`InvAt.novol`, replaced by c-2a-ii) fails of it. -/
theorem mem2_volatile : ¬ ∀ b blk, mem2.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k :=
  fun h => h 0 _ rfl 4 0 (Block.volatileAt_of_volAtB (by decide +kernel))

/-- Block 1 has none. -/
theorem mem2_local : LocalNoVol mem2 1 := fun blk h => by
  simp only [mem2, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at h; subst h
  exact Block.not_volatileAt_of_volFree (by decide +kernel)

theorem mem2_hit0 : ¬ IR.NoVolHit mem2 0 4 4 :=
  fun h => h _ rfl (Block.volBits_255 4 (by decide) (by decide) (by decide +kernel))

/-- Temporary 1 holds `p`, temporary 2 `q`. -/
abbrev ρpq (p q : Ptr) : Cfg.Temps := (Cfg.Temps.init.set ⟨.ptr, ⟨1⟩⟩ (.ptr p)).set ⟨.ptr, ⟨2⟩⟩ (.ptr q)

theorem plain_load : mem2.Load (.int 4 true) 4 (.blk 1 4 .whole) 1 4 mem2 (.int 7) :=
  .mk (.blk rfl rfl rfl (by decide) (aligned_at (b := 1) rfl rfl (by decide))) rfl
    (.int (exposeInts _ [7, 0, 0, 0]) rfl)

/-- **The ordinary load from block 1 steps**, reading `7`, its
`NoVolHit` premise given by `LocalNoVol`, block 0's volatile bytes
notwithstanding. -/
theorem lc_load_unrelated_block :
    InstrStep G (ρpq (.blk 1 4 .whole) (.blk 1 4 .whole)) (.load (t := .cint) ⟨3⟩ (.temp ⟨1⟩) 4 .plain) mem2
      ((ρpq (.blk 1 4 .whole) (.blk 1 4 .whole)).set ⟨.cint, ⟨3⟩⟩ (.int 7)) mem2 :=
  .load (q := .blk 1 4 .whole) (by decide) plain_load (mem2_local.hit 4 4)

/-- **The fact is kept through C's load**, as a combined operation's
store uses its load's witness (`MidHAt.step`, `compStage_stuck`). -/
example : IR.NoVolHit mem2 1 4 4 :=
  (mem2_local.hit 4 4).keep (VolKeep.loadV (Mem.LoadV.ofNonChar plain_load (fun _ h => by cases h)))

/-! ### The initialisations of a local, beside a volatile global

Slot 0 is block 1 of `mem2`, a plain local; block 0 is the volatile
global. The initialisation sites take `LocalNoVol` of the local's block
(`InvAt.zeroNoVol`, `InvAt.stringNoVol`, `InvAt.initNoVol`), which
holds though the memory has a volatile byte. -/

/-- Slot 0 is block 1. -/
def Gs : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 1 else none }

/-- **A scalar initialisation of the local** (`zeroRun_init`, as
`Step.initV`'s lowered `init`): its `NoVolHit` premise from `LocalNoVol`. -/
example : ZeroRun Gs (ρpq (.blk 1 4 .whole) (.blk 1 4 .whole)) mem2 [.instr (.init (t := .cint) (.temp ⟨1⟩) (.const 1) 4)]
    ((mem2.commit (.blk 1 4 .whole) true).update 1 (Mem.setBytes plainB 4 ((bytesOfInt 4 1).map .int))) :=
  zeroRun_init (s := 0) (x := .int 1) rfl (C.Mem.MemEq.refl _) (by decide) (by decide)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_at (b := 1) rfl rfl (by decide))) rfl rfl) mem2_local

/-- **A zero fill of the local** (`zgood_zero`, as `Step.initZero`'s
lowered `init` of an `int`): its no-volatile premise from `LocalNoVol`. -/
example (L' : List St) (B : Lc.Cont) (ρ : Cfg.Temps) :
    ∃ F, ZGood Gs (L', B) (mem2.update 1 (Mem.setBytes plainB 0 (List.replicate (1 * 4) (.int 0)))) F
      ([] ++ [.instr (.init (.slot 0) (constOf .b32 false 0) 1)] ++ L', B) ρ mem2 :=
  zgood_zero (s := 0) (n := 0) .zero (.one rfl) rfl (C.Mem.MemEq.refl _) rfl rfl rfl (by decide) (by decide)
    (mem2_local plainB rfl)

/-- **A string initialisation of the local** (`zgood_strSt`, as
`Step.initString`'s lowered `init`s, here of the 4 bytes of `"\x07"`
padded): its no-volatile premise from `LocalNoVol`. -/
example {tgt : List St × Lc.Cont} {mC : C.Mem} {F : Nat} (L' : List St) (B : Lc.Cont)
    (hk : ∀ ρ' mL', C.Mem.MemEq (mem2.update 1 (Mem.setBytes plainB 0 (([7, 0, 0, 0] : List (BitVec 8)).map .int))) mL' →
      ZGood Gs tgt mC F (L', B) ρ' mL') (ρ : Cfg.Temps) :
    ZGood Gs tgt mC F ([] ++ [.instr (.init (.slot 0) (constOf .b32 false (C.natOfBytes [7, 0, 0, 0] : Nat)) 1)] ++ [] ++ L', B)
      ρ mem2 := by
  have h := zgood_strSt (G := Gs) (s := 0) (F := F) (tgt := tgt) (mC := mC) rfl
    (.cons (n := 0) (bs := [7, 0, 0, 0]) (by simp) rfl .zero .nil) (L := L') (B := B) (mC₀ := mem2) (blk := plainB)
    rfl rfl rfl (by decide) (by decide) (mem2_local plainB rfl) (by simpa using hk) ρ mem2 (C.Mem.MemEq.refl _)
  simpa [pieceLen] using h

/-! ### A cast-away-`volatile` access stuck only on the hit -/

/-- `*(int *)&v[1]` is an ordinary access of block 0's bytes `[4, 8)`. -/
theorem nload_ord (a : Act) : OrdAccess ⟨L, a⟩ nload (mem 8 seven vI2) 0 4 4 :=
  .scalar (c := .int 4 true) (al := 4) rfl rfl (by simp [C.EntryRead, nload, lv]) rfl (resolve4 (Nat.le_refl _)) (by vslice)

/-- It hits a volatile byte. -/
theorem nload_hits : ¬ IR.NoVolHit (mem 8 seven vI2) 0 4 4 :=
  fun h => h _ rfl (Block.volBits_255 4 (by decide) (by decide) (by decide +kernel))

/-- Its lowered load, of temporary 1's `&v[1]`, is stuck ... -/
theorem lc_nload_stuck {es : Array LeanCFrontend.Ast.EnumInfo} :
    ¬ ∃ ρ' m', InstrStep G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (.load (t := .cint) ⟨3⟩ (.temp ⟨1⟩) 4 (readKind T es intTy))
      (mem 8 seven vI2) ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    obtain ⟨_, _, hl₀⟩ := Mem.LoadV.toLoad hl
    cases hl₀ with
    | mk hr _ _ => cases hr; exact nload_hits hnv

/-- ... only on the hit: in `memN`, the same bytes not volatile, it
steps, reading `7`. -/
theorem lc_nload_memN_steps {es : Array LeanCFrontend.Ast.EnumInfo} :
    InstrStep G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (.load (t := .cint) ⟨3⟩ (.temp ⟨1⟩) 4 (readKind T es intTy)) memN
      ((ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)).set ⟨.cint, ⟨3⟩⟩ (.int 7)) memN :=
  .load (q := .blk 0 4 .whole) (by decide)
    (Mem.LoadV.ofNonChar (.mk (.blk rfl rfl rfl (by decide) (aligned_at (b := 0) rfl rfl (by decide))) rfl
      (.int (exposeInts _ [7, 0, 0, 0]) rfl)) (fun _ h => by cases h))
    (LocalNoVol.hit (b := 0) (fun blk h => by
      simp only [memN, ↓reduceIte, Option.some.injEq] at h; subst h
      exact Block.not_volatileAt_of_volFree (by decide +kernel)) 4 4)

/-- **The access-level fact makes the hit undefined**: as `vol_obj_nonvol_read_ub`
says it is. -/
example (a : Act) (hva : VolAccAt L a nload (mem 8 seven vI2)) : RedUB ⟨L, a⟩ nload (mem 8 seven vI2) :=
  Classical.byContradiction fun hu => nload_hits (hva.here (nload_ord a) hu)

/-- **The stuck load goes wrong, at the location**: C's redex has a
`Red` step (`vol_obj_nonvol_read_steps`), so `step_load_stuck` takes its
`RedUB` arm. -/
example (a : Act) (hva : VolAccAt L a nload (mem 8 seven vI2)) : Wrongs L a nload (mem 8 seven vI2) :=
  step_load_stuck (e := lv intTy) (G := G) (ρ := ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (pa := .temp ⟨1⟩) rfl rfl (.inl rfl)
    (.inl ⟨_, _, .refl, by decide⟩) lc_nload_stuck (by simp [LocalNoEntryRead, lv]) hva

/-- `*(int *)p`, `p` evaluated to `&v[1]`: a designator operand still to
step to its location (`Red.deref`). -/
def derefK : RExpr := .op (.deref (rv (.mk (.pointer intTy) {} none)) false) intTy [.val (.ptr (.blk 0 4 .whole)) []]

/-- **The stuck load goes wrong, after the operand's catch-up**: the
fact is carried along C's step to the location (`Wrongs.op1Ls`,
`VolAccAt.star`). The conversion records a replaced conversion path
(`rp`, here `[.usualArith]`), which the catch-up keeps. -/
example (a : Act)
    (hva : VolAccAt L a (.op (.conv .lvalue (lv intTy) false false [.usualArith]) intTy [derefK]) (mem 8 seven vI2)) :
    Wrongs L a (.op (.conv .lvalue (lv intTy) false false [.usualArith]) intTy [derefK]) (mem 8 seven vI2) :=
  step_load_stuck (e := lv intTy) (G := G) (ρ := ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (pa := .temp ⟨1⟩) rfl rfl (.inl rfl)
    (.inl ⟨_, _, .single (.red .deref), by decide⟩)
    lc_nload_stuck (by simp [LocalNoEntryRead, lv]) hva

/-- `*(int *)p = 1`, `p` evaluated to `&v[1]`: the store through a
non-volatile lvalue, its designator still to step (`derefK`). -/
def nstoreK : RExpr :=
  .op (.assign (lv intTy) (rv intTy)) intTy [derefK, .val (.int 1) []]

/-- Its lowered store, of `1` through temporary 1's `&v[1]`, is stuck on
the hit (block 0 is writable, the store resolves). -/
theorem lc_nstore_stuck :
    ¬ ∃ ρ' m', InstrStep G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (.store (t := .cint) (.temp ⟨1⟩) (.const 1) 4)
      (mem 8 seven vI2) ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | store he _ hs hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    cases hs with
    | mk hr _ _ _ => cases hr; exact nload_hits hnv

/-- **C's store has a `Red` step** (`SemTestsVolatile.nstore`, the same
assignment at the location) ... -/
theorem red_nstore (a : Act) : ∃ r m', Red ⟨L, a⟩ SemTestsVolatile.nstore (mem 8 seven vI2) r m' :=
  ⟨_, _, .assign rfl rfl (fun i j f g _ hf _ ⟨x, hx, _⟩ => by
      rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp at hx)
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by simp [WriteClash])⟩

/-- ... and is undefined (`RedUB.volObj`), as `VolAccAt` makes it. -/
theorem nstore_ub (a : Act) : RedUB ⟨L, a⟩ SemTestsVolatile.nstore (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel)) (by vslice)

/-- ... **and the stuck store goes wrong**, after the designator's
catch-up (`step_assign_stuck`, through `RedUB`: `Wrongs.op2Ls` carries
the fact along C's step to the location). -/
example (a : Act) (hva : VolAccAt L a nstoreK (mem 8 seven vI2)) : Wrongs L a nstoreK (mem 8 seven vI2) :=
  step_assign_stuck (lv := lv intTy) (G := G) (ρ := ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (pa := .temp ⟨1⟩) (v := .const 1)
    rfl rfl (.inl rfl) (.inl ⟨_, _, .single (.red .deref), by decide⟩)
    (.inl ⟨_, _, .refl, by decide, TyOK.int (by decide)⟩) lc_nstore_stuck hva

/-! ### The overflow builtin's store, beside a hit

`__builtin_add_overflow(1, 2, (int *)&v[1])`: the store of the sum
through its third argument is an ordinary access of `int` (`accessed`'s
overflow case, `OrdAccess.scalar`), the one `ovf_tail`'s stuck branch
discharges from `NodeEnv.volAcc`. Here it hits `v[1]`'s volatile bytes,
C's `Red.overflow` has a step (the store resolves into writable
storage), and the access-level fact makes the redex undefined. -/

/-- `(int *)p`, the third argument's expression. -/
def ovfArg : Ast.Expr := .mk (.intConst 0) (.mk (.pointer intTy) {} none) .rvalue default

/-- The builtin, its operands evaluated. -/
def ovfR : RExpr :=
  .op (.builtin (.overflow .add) ⟨[rv intTy, rv intTy, ovfArg]⟩ "__builtin_add_overflow" false) (.mk (.int .bool) {} none)
    [.val (.int 1) [], .val (.int 2) [], .val (.ptr (.blk 0 4 .whole)) []]

theorem ovfR_ord (a : Act) : OrdAccess ⟨L, a⟩ ovfR (mem 8 seven vI2) 0 4 4 :=
  .scalar (c := .int 4 true) (al := 4) (e := none) rfl rfl (by simp [C.EntryRead, ovfR]) rfl (resolve4 (Nat.le_refl _)) (by vslice)

theorem red_ovfR (a : Act) : ∃ r m', Red ⟨L, a⟩ ovfR (mem 8 seven vI2) r m' :=
  ⟨_, _, .overflow rfl rfl rfl noConflict_nil3 (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl)⟩

/-- The store's redex is undefined (`RedUB.volObj`). -/
theorem ovfR_ub (a : Act) : RedUB ⟨L, a⟩ ovfR (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel)) (by vslice)

/-- **The access-level fact makes the store's hit undefined.** -/
example (a : Act) (hva : VolAccAt L a ovfR (mem 8 seven vI2)) : RedUB ⟨L, a⟩ ovfR (mem 8 seven vI2) :=
  Classical.byContradiction fun hu => nload_hits (hva.here (ovfR_ord a) hu)

/-! ### A structure copy, from or into a volatile structure

`struct a { int x; int y; }` (entry 7 of `SemTestsStructAbi.L`'s table,
8 bytes, no padding). In `aMem`, block 0 is a `volatile struct a` (all 8
bytes volatile) and block 1 a plain one. The lowered `copy` of 8 bytes
between them is stuck on block 0's volatile bytes, in either direction,
and `copy_aggLocs`'s no-step branch gives `Wrongs`. Its two `RedUB`
branches are the ones these copies reach: C's read of block 0 steps
(`red_aLoad`), and so does, after C's read of block 1 (`red_aLoadPlain`,
to `plainRead`), the store of that value, with its footprint, into block
0 in the memory after the read (`red_aStore`), the store `copy_aggLocs`
takes C to; both are undefined (`aAcc_ub`). So the source's branch
(`t = *(struct a *)&va`, the read hits) or the destination's
(`*(struct a *)&va = t`, the store hits) concludes, each from
`VolAccAt`. The examples assert `Wrongs` only, not which branch. -/

section
open SemTestsStructAbi (aComp aTy cs2 laidOut_flat novol_flat)

/-- `L` and the activation of `SemTestsStructAbi`. -/
abbrev La : Linked := SemTestsStructAbi.L
abbrev aa : Act := SemTestsStructAbi.X.act

/-- A `volatile struct a`, all 8 bytes volatile. -/
def vaBlk : Block :=
  { SemTestsStructAbi.objWith 8 (.object true) (.int 7) with
    ty := La.declTy 0 (.mk (.composite 7) { volatile := true } none) }

/-- A plain `struct a`. -/
def paBlk : Block := { SemTestsStructAbi.objWith 8 (.object true) (.int 7) with ty := La.declTy 0 aTy }

/-- Block 0 the volatile structure, block 1 the plain one. -/
def aMem : Mem :=
  { SemTests.mem1 vaBlk with blocks := fun b => if b = 0 then some vaBlk else if b = 1 then some paBlk else none, next := 2 }

theorem aMem_hit0 : ¬ IR.NoVolHit aMem 0 0 8 :=
  fun h => h _ rfl (Block.volBits_255 0 (by decide) (by decide) (by decide +kernel))

/-- `struct a` has no padding byte. -/
theorem a_nopad (o : Nat) : ¬ PadAt La.target (La.comps aa.unit) (La.enums aa.unit) (.composite 7) o := by
  intro h
  cases h with
  | comp hd hlt _ hp =>
    have hd' : cs2[7]? = some aComp := rfl
    change cs2[7]? = _ at hd; rw [hd'] at hd; cases hd
    by_cases h4 : o < 4
    · have := hp { name := some "x", type := SemTests.intTy, offset := 0, align := 4 } (by simp [aComp])
        ⟨Nat.zero_le _, fun s hs => by
          cases hs; have : (La.target.intLayout .int).size = 4 := rfl; dsimp only; omega⟩
      cases this
    · have := hp { name := some "y", type := SemTests.intTy, offset := 4, align := 4 } (by simp [aComp])
        ⟨by dsimp only; omega, fun s hs => by
          cases hs; have : (La.target.intLayout .int).size = 4 := rfl; dsimp only; simp only [aComp] at hlt; omega⟩
      cases this

/-- The operand that names the structure: the local `s`, which names no
object in this activation (`SemTestsStructAbi.X` has no locals), so the
accesses are judged by the bytes (`VolTouchAgg`'s unnamed case), as
`*(struct a *)&va`'s are. -/
def aLv : Ast.Expr := SemTestsStructAbi.lv aTy

/-- `aLv = aLv`, its two operands at their locations. -/
def aCopy (d s : Ptr) (rp : List ConvKind := []) : RExpr :=
  .op (.assign aLv (.mk (.conv .lvalue aLv false false rp) aTy .rvalue default)) aTy
    [.loc d [], .op (.conv .lvalue aLv false false rp) aTy [.loc s []]]

/-- The lowered copy of 8 bytes from temporary 2's `q` into temporary
1's `p`, one of them block 0's, is stuck, whatever its padding offsets. -/
theorem lc_aCopy_stuck {p q : Ptr} {pad : List Nat} (hpq : p = .blk 1 0 .whole ∧ q = .blk 0 0 .whole ∨ p = .blk 0 0 .whole ∧ q = .blk 1 0 .whole) :
    ¬ ∃ ρ' m', InstrStep G (ρpq p q) (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 8 pad) aMem ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | copy _ _ hd hs hRd hRs _ _ _ _ hnd hns =>
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hq : (Expr.temp (t := .ptr) ⟨2⟩).eval G (ρpq (.blk 1 0 .whole) (.blk 0 0 .whole)) = some (.ptr (.blk 0 0 .whole)) := by decide
      rw [hq] at hs; cases hs; cases hRs; exact aMem_hit0 hns
    · have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval G (ρpq (.blk 0 0 .whole) (.blk 1 0 .whole)) = some (.ptr (.blk 0 0 .whole)) := by decide
      rw [hq] at hd; cases hd; cases hRd; exact aMem_hit0 hnd

/-- A lowering context of `SemTestsStructAbi.P`, for `copy_aggLocs`'s
padding offsets. -/
def aX : ECtx := { T := La.target, P := SemTestsStructAbi.P.view, slotOf := fun _ => none }

/-- `struct a` has no byte `padB` takes for padding. -/
theorem a_padB (o : Nat) : Compile.padB La.target cs2 #[] (cs2.size + 1) (.composite 7) o = false := by
  have hd' : cs2[7]? = some aComp := rfl
  have hl : layoutSize La.target cs2 #[] SemTests.intTy.ty = some 4 := rfl
  have hp : ∀ f o, Compile.padB La.target cs2 #[] f SemTests.intTy.ty o = false := fun f o => by
    unfold Compile.padB; rfl
  rw [Compile.padB, hd']
  simp [aComp, Compile.memberCoversB, hl, hp]
  intro h₁ h₂; exact ⟨h₂, of_decide_eq_true h₁⟩

/-- The lowered copy of `struct a` zeroes no padding byte, as it has
none (`a_padB`, `a_nopad`): `copy_aggLocs`'s padding premise. -/
theorem a_aggPad (o : Nat) :
    o ∈ Compile.aggPad aX.T aX.P.composites aX.P.enums 7 8 ↔ o < 8 ∧ PadAt La.target (La.comps aa.unit) (La.enums aa.unit) aLv.ty.ty o := by
  rw [Compile.mem_aggPad]
  exact ⟨fun ⟨_, h⟩ => absurd h (by rw [show aX.T = La.target from rfl, show aX.P.composites = cs2 from rfl, show aX.P.enums = #[] from rfl, a_padB o]; decide),
    fun ⟨_, h⟩ => absurd h (a_nopad o)⟩

theorem aggOK_assign {rp : List ConvKind} :
    Progress.AggOK La.target (La.comps aa.unit) (La.enums aa.unit) (.assign aLv (.mk (.conv .lvalue aLv false false rp) aTy .rvalue default)) aTy :=
  ⟨⟨7, rfl⟩, rfl, rfl, novol_flat rfl rfl rfl rfl, laidOut_flat rfl rfl⟩

theorem aggOK_read {rp : List ConvKind} : Progress.AggOK La.target (La.comps aa.unit) (La.enums aa.unit) (.conv .lvalue aLv false false rp) aTy :=
  ⟨rfl, novol_flat rfl rfl rfl rfl, ⟨7, rfl⟩, rfl⟩

theorem aMem_resolve0 : aMem.Resolve (aMem.norm (.blk 0 0 .whole)) 8 4 0 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of aMem 0 _ 0 4 rfl (by decide) (Nat.dvd_zero 4))

/-- **C's read of the volatile structure steps** (`Red.loadAgg`) ... -/
theorem red_aLoad : ∃ r m', Red ⟨La, aa⟩ (.op (.conv .lvalue aLv false false []) aTy [.loc (.blk 0 0 .whole) []]) aMem r m' :=
  ⟨_, _, .loadAgg rfl (novol_flat rfl rfl rfl rfl) rfl rfl rfl (.mk aMem_resolve0 rfl) (fun _ _ h => by
    simp [WriteClash] at h)⟩

theorem aMem_resolve1 : aMem.Resolve (aMem.norm (.blk 1 0 .whole)) 8 4 1 0 :=
  .blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of aMem 1 _ 0 4 rfl (by decide) (Nat.dvd_zero 4))

/-- The value and footprint of the whole read of the plain structure:
its bytes, with the read's bits and bytes (`Red.loadAgg`). -/
def plainRead : RExpr :=
  .val (.agg (Mem.getBytes paBlk 0 8)) ([] ++ aggBits 1 0 8 ++ aggTouches false 1 0 8)

/-- **C's read of the plain structure steps to `plainRead`** ... -/
theorem red_aLoadPlain :
    Red ⟨La, aa⟩ (.op (.conv .lvalue aLv false false []) aTy [.loc (.blk 1 0 .whole) []]) aMem plainRead
      (aMem.commit (.blk 1 0 .whole) true) :=
  .loadAgg rfl (novol_flat rfl rfl rfl rfl) rfl rfl rfl (.mk aMem_resolve1 rfl) (fun _ _ h => by
    simp [WriteClash] at h)

/-- The read's footprint holds reads only. -/
theorem plainRead_reads : ∀ x ∈ ([] ++ aggBits 1 0 8 ++ aggTouches false 1 0 8 : Footprint), x.write = false := by
  intro x hx; simp only [List.nil_append, List.mem_append, aggBits, aggTouches, List.mem_map] at hx
  rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- ... **and so does the store of it into the volatile structure**
(`Red.assignAgg`), in the memory after the read, with that footprint:
the store `copy_aggLocs` takes C to. -/
theorem red_aStore :
    ∃ r m', Red ⟨La, aa⟩ (.op (.assign aLv (.mk (.conv .lvalue aLv false false []) aTy .rvalue default)) aTy
      [.loc (.blk 0 0 .whole) [], plainRead]) (aMem.commit (.blk 1 0 .whole) true) r m' :=
  ⟨_, _, .assignAgg rfl (novol_flat rfl rfl rfl rfl) rfl rfl rfl (by
      intro i j f g hij hf hg ⟨x, hx, y, hy, _, hw⟩
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hf hg <;> subst hf <;> subst hg <;>
        simp_all)
    (SemTestsStructAbi.padStore_noPad (laidOut_flat rfl rfl) a_nopad) (.mk aMem_resolve0 rfl (by writable_bytes) rfl)
    (fun _ _ ⟨x, hx, hw, _⟩ => by rw [plainRead_reads x (by simpa using hx)] at hw; cases hw)
    (fun h => by
      change AggSrcOverlap ([] ++ aggBits 1 0 8 ++ aggTouches false 1 0 8) 0 0 8 at h
      obtain ⟨_, h, _⟩ := h
      have := congrArg List.head? h; simp [aggTouches, aggBits, List.range_succ, Footprint.base] at this)⟩

/-- Both the read of the volatile structure and that store into it are
undefined (`RedUB.volAgg`, as `SemTestsVolCases.agg_vol_ub`), as
`VolAccAt` makes them. -/
theorem aAcc_ub :
    RedUB ⟨La, aa⟩ (.op (.conv .lvalue aLv false false []) aTy [.loc (.blk 0 0 .whole) []]) aMem ∧
      RedUB ⟨La, aa⟩ (.op (.assign aLv (.mk (.conv .lvalue aLv false false []) aTy .rvalue default)) aTy
        [.loc (.blk 0 0 .whole) [], plainRead]) (aMem.commit (.blk 1 0 .whole) true) := by
  have hv : vaBlk.VolAggAt 0 8 :=
    Or.inl (VolFacts.aggExact VolFacts.volDepth (by decide +kernel) (by decide +kernel))
  exact ⟨.volAgg (c := 7) rfl rfl (novol_flat rfl rfl rfl rfl) rfl rfl rfl aMem_resolve0 (fun _ _ _ _ h => by cases h)
      rfl hv,
    .volAgg (c := 7) rfl rfl (novol_flat rfl rfl rfl rfl) rfl rfl rfl aMem_resolve0
      (fun _ _ _ _ _ => laidOut_flat rfl rfl) rfl hv⟩

/-- **A copy from the volatile structure goes wrong**, through the
source's `RedUB` branch; its conversion with a replaced conversion path
(`rp`, here `[.usualArith]`), which `copy_aggLocs` keeps. -/
example (hva : VolAccAt La aa (aCopy (.blk 1 0 .whole) (.blk 0 0 .whole) [.usualArith]) aMem) :
    Wrongs La aa (aCopy (.blk 1 0 .whole) (.blk 0 0 .whole) [.usualArith]) aMem :=
  (copy_aggLocs (X := aX) (G := G) (ρ := ρpq (.blk 1 0 .whole) (.blk 0 0 .whole)) (pa := .temp ⟨1⟩) (pb := .temp ⟨2⟩) (by decide) (by decide)
    rfl rfl rfl (by decide) a_aggPad aggOK_assign aggOK_read hva).2 (lc_aCopy_stuck (.inl ⟨rfl, rfl⟩))

/-- **A copy into the volatile structure goes wrong**, through the
destination's `RedUB` branch. -/
example (hva : VolAccAt La aa (aCopy (.blk 0 0 .whole) (.blk 1 0 .whole)) aMem) : Wrongs La aa (aCopy (.blk 0 0 .whole) (.blk 1 0 .whole)) aMem :=
  (copy_aggLocs (X := aX) (G := G) (ρ := ρpq (.blk 0 0 .whole) (.blk 1 0 .whole)) (pa := .temp ⟨1⟩) (pb := .temp ⟨2⟩) (by decide) (by decide)
    rfl rfl rfl (by decide) a_aggPad aggOK_assign aggOK_read hva).2 (lc_aCopy_stuck (.inr ⟨rfl, rfl⟩))

end

/-! ### A positive copy stuck on either operand's hit -/

/-- `__builtin_memcpy(d, s, n)`, its operands evaluated. -/
def cpR (d s : Ptr) (n : Int) : RExpr :=
  .op (.builtin .memcpy ⟨[rv intTy, rv intTy, rv intTy]⟩ "__builtin_memcpy" false) intTy
    [.val (.ptr d) [], .val (.ptr s) [], .val (.int n) []]

theorem copyLen4 : (BitVec.ofInt 64 4).toNat = 4 := by decide

/-- The lowered copy of 4 bytes from temporary 2's `q` into temporary
1's `p`, one of them at block 0's volatile bytes, is stuck. -/
theorem lc_copy_stuck {p q : Ptr} (hpq : p = .blk 0 4 .whole ∧ q = .blk 1 4 .whole ∨ p = .blk 1 4 .whole ∧ q = .blk 0 4 .whole) :
    ¬ ∃ ρ' m', InstrStep G (ρpq p q) (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 4 []) mem2 ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | copy _ _ hd hs hRd hRs _ _ _ _ hnd hns =>
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval G (ρpq (.blk 0 4 .whole) (.blk 1 4 .whole)) = some (.ptr (.blk 0 4 .whole)) := by decide
      rw [hq] at hd; cases hd; cases hRd; exact mem2_hit0 hnd
    · have hq : (Expr.temp (t := .ptr) ⟨2⟩).eval G (ρpq (.blk 1 4 .whole) (.blk 0 4 .whole)) = some (.ptr (.blk 0 4 .whole)) := by decide
      rw [hq] at hs; cases hs; cases hRs; exact mem2_hit0 hns

/-- **A copy into the volatile bytes goes wrong** (`copy_vals`'s no-step
branch, through the destination's access). -/
example (a : Act) (X : ECtx) (hva : VolAccAt L a (cpR (.blk 0 4 .whole) (.blk 1 4 .whole) 4) mem2) :
    Wrongs L a (cpR (.blk 0 4 .whole) (.blk 1 4 .whole) 4) mem2 :=
  (copy_vals (X := X) (fl := false) (n := 0) (n₁ := 3) (pd := .temp ⟨1⟩) (ps := .temp ⟨2⟩) (G := G)
    (ρ := ρpq (.blk 0 4 .whole) (.blk 1 4 .whole)) (by decide) (by decide) (.temp (by decide)) (by omega) (by decide) (by decide)
    hva).2 ⟨rfl, by rw [copyLen4]; exact .inl (lc_copy_stuck (.inl ⟨rfl, rfl⟩))⟩

/-- **A copy from the volatile bytes goes wrong** (through the source's
access). -/
example (a : Act) (X : ECtx) (hva : VolAccAt L a (cpR (.blk 1 4 .whole) (.blk 0 4 .whole) 4) mem2) :
    Wrongs L a (cpR (.blk 1 4 .whole) (.blk 0 4 .whole) 4) mem2 :=
  (copy_vals (X := X) (fl := false) (n := 0) (n₁ := 3) (pd := .temp ⟨1⟩) (ps := .temp ⟨2⟩) (G := G)
    (ρ := ρpq (.blk 1 4 .whole) (.blk 0 4 .whole)) (by decide) (by decide) (.temp (by decide)) (by omega) (by decide) (by decide)
    hva).2 ⟨rfl, by rw [copyLen4]; exact .inl (lc_copy_stuck (.inr ⟨rfl, rfl⟩))⟩

/-- **C's copy has a `Red` step in both directions** (disjoint blocks,
a writable destination, empty footprints): so where the lowered copy is
stuck on a hit, only `RedUB` makes the redex go wrong. -/
theorem red_memcpy_both (a : Act) :
    (∃ r m', Red ⟨L, a⟩ (cpR (.blk 0 4 .whole) (.blk 1 4 .whole) 4) mem2 r m') ∧
      ∃ r m', Red ⟨L, a⟩ (cpR (.blk 1 4 .whole) (.blk 0 4 .whole) 4) mem2 r m' :=
  ⟨⟨_, _, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_at (b := 0) rfl rfl (by decide)))
      (.blk rfl rfl rfl (by decide) (aligned_at (b := 1) rfl rfl (by decide))) rfl (by writable_bytes) rfl (.inl (by decide))⟩,
    ⟨_, _, .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_at (b := 1) rfl rfl (by decide)))
      (.blk rfl rfl rfl (by decide) (aligned_at (b := 0) rfl rfl (by decide))) rfl (by writable_bytes) rfl (.inl (by decide))⟩⟩

/-! ### A zero-length copy needs no witness -/

/-- **`memcpy` of 0 bytes is no ordinary access**, whatever its
pointers: `VolAccAt` asks nothing of it. -/
theorem cpR_zero_no_access (X : C.Ctx) (d s : Ptr) (m : Mem) (b off n : Nat) : ¬ OrdAccess X (cpR d s 0) m b off n := by
  intro h
  cases h <;> simp_all [cpR, C.accessed]

/-- **Its lowered copy steps with both pointers at volatile bytes**: the
zero-length `copy` (`InstrStep.copyZero`) checks the source as a
zero-length argument (`ZeroArg`) and the destination's writability
(`ZeroDst`), no `NoVolHit`. -/
theorem lc_copy_zero_volatile :
    InstrStep G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 0 []) mem2 (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) mem2 :=
  .copyZero (pd := .blk 0 4 .whole) (ps := .blk 0 4 .whole) (by decide) (by decide) (.blk ⟨.blk rfl rfl rfl (by decide), _, rfl, by zero_dst⟩) (.blk (.blk rfl rfl rfl (by decide)))


/-- **C's zero-length copy steps too** (`Red.memcpyZero`), at the same
volatile pointers, leaving the memory as it is. -/
theorem red_memcpyZero_volatile (a : Act) :
    Red ⟨L, a⟩ (cpR (.blk 0 4 .whole) (.blk 0 4 .whole) 0) mem2 (.val (.ptr (.blk 0 4 .whole)) ([] ++ [] ++ [] : Footprint).settleCall) mem2 :=
  .memcpyZero noConflict_nil3 (by decide) (.blk ⟨.blk rfl rfl rfl (by decide), _, rfl, by zero_dst⟩) (.blk (.blk rfl rfl rfl (by decide)))

theorem copyLen0 : (BitVec.ofInt 64 0).toNat = 0 := by decide

/-- **`copy_vals` takes the zero-length copy's step**: its forward
branch, on the lowered `copyZero` above, gives `AdvAt`; of a C redex
that is not undefined (`¬ Wrongs`, a hypothesis, as in `MatchTests`),
that is C's steps, with the memory unchanged (`mem2` to `mem2`), to an
expression matching the copy's lowered result, temporary 1, which holds
the destination pointer (`.blk 0 4 .whole`). `VolAccAt` is passed but asks
nothing of the redex (`cpR_zero_no_access`). -/
example (a : Act) (X : ECtx) (hva : VolAccAt L a (cpR (.blk 0 4 .whole) (.blk 0 4 .whole) 0) mem2)
    (hdef : ¬ Wrongs L a (cpR (.blk 0 4 .whole) (.blk 0 4 .whole) 0) mem2) :
    (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) ⟨.ptr, ⟨1⟩⟩ = .ptr (.blk 0 4 .whole) ∧
      ∃ k', RStarB L a (cpR (.blk 0 4 .whole) (.blk 0 4 .whole) 0) mem2 k' mem2 ∧
        MRAt X G (ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) mem2 false k' 0 [] (some ⟨.ptr, .temp ⟨1⟩⟩) 3 := by
  refine ⟨by decide, ?_⟩
  rcases (copy_vals (X := X) (fl := false) (n := 0) (n₁ := 3) (pd := .temp ⟨1⟩) (ps := .temp ⟨2⟩) (G := G)
    (ρ := ρpq (.blk 0 4 .whole) (.blk 0 4 .whole)) (by decide) (by decide) (.temp (by decide)) (by omega) (by decide) (by decide)
    hva).1 _ _ _ (.instr (by rw [copyLen0]; exact lc_copy_zero_volatile)) with hw | ⟨k', hs, hm⟩
  · exact absurd hw hdef
  · exact ⟨k', hs, by simpa [flatS] using hm⟩

/-! ### The witness carried across a block update -/

/-- Block 1 with its first byte indeterminate. -/
def plainU : Block := { plainB with contents := fun i => if i = 0 then .undef else seven i }

/-- `mem2` with block 1's first byte indeterminate. -/
def memU : Mem :=
  { mem2 with blocks := fun b => if b = 0 then some (blk 8 seven vI2) else if b = 1 then some plainU else none }

theorem memU_local : LocalNoVol memU 1 := fun blk h => by
  simp only [memU, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at h; subst h
  exact Block.not_volatileAt_of_volFree (by decide +kernel)

/-- A character read of that byte picks `x` and writes it back
(`LoadChar.pick`): the memory after the read is not the one before. -/
theorem pick_load (x : BitVec 8) :
    memU.LoadV (.int 1 false) 1 (.blk 1 0 .whole) 1 0 (memU.update 1 (Mem.setBytes plainU 0 [.int x]))
      (.int (intOfBytes false [x])) :=
  .char (.pick (.mk (.blk rfl rfl rfl (by decide) (aligned_at (b := 1) rfl rfl (by decide))) rfl
    (.indet (by decide) (by decide) (.other (fun _ _ h => by cases h) .nil) rfl)) rfl rfl rfl)

/-- The read changes block 1: its first byte is no longer indeterminate. -/
theorem pick_changes (x : BitVec 8) : memU.update 1 (Mem.setBytes plainU 0 [.int x]) ≠ memU := fun h => by
  have := congrArg (fun m : Mem => (m.blocks 1).map (·.contents 0)) h
  simp [Mem.update, Mem.setBytes, memU, plainU] at this

/-- **The read's witness, carried into the updated memory, lets the
write step**: as a combined operation's store uses its load's
(`VolKeep.loadV`), for the byte the read wrote back. -/
theorem store_after_pick (x : BitVec 8) :
    ∃ m', InstrStep G (ρpq (.blk 1 0 .whole) (.blk 1 0 .whole)) (.store (t := .int .b8 false) (.temp ⟨1⟩) (.const 5) 1)
      (memU.update 1 (Mem.setBytes plainU 0 [.int x])) (ρpq (.blk 1 0 .whole) (.blk 1 0 .whole)) m' := by
  have hb : (memU.update 1 (Mem.setBytes plainU 0 [.int x])).blocks 1 = some (Mem.setBytes plainU 0 [.int x]) := by
    simp [Mem.update]
  exact ⟨_, .store (q := .blk 1 0 .whole) (by decide) rfl
    (.mk (.blk hb rfl rfl (by simp [Mem.setBytes, plainU, plainB, SemTestsVolatile.blk, Cfg.chunkOf]; decide) (aligned_at (b := 1) hb rfl (by decide))) hb
      (show plainU.WritableBytes 0 1 by writable_bytes) rfl)
    ((memU_local.hit 0 1).keep (VolKeep.loadV (pick_load x)))⟩

/-! ### The witness carried across a dead block's placement

`SemTestsLostFrag.ownDeadU`: block 0 holds a fragment of a pointer to
block 2, `x`, dead and never placed. The integer read of that byte
records an address for `x` (`RevealDead.fresh`, through the read's
`ExposeFrags`), updating block 2. A `NoVolHit` witness for block 2 is
kept through the read (`VolKeep.load`, by `VolKeep.revealDead`). -/

section
open SemTestsLostFrag (ownDeadU ownPlaced deadU ownDeadU_blocks2 ownPlaced_blocks2 notLive_dead ownU_deadAddr
  ownPlaced_intBytes)

/-- The read of the fragment's byte, placing `x` at `0x1234`. -/
theorem dead_load : Mem.Load ownDeadU (.int 1 false) 1 (.blk 0 0 .whole) 0 0 (ownPlaced 0x1234) (.int 0x34) := by
  have hd : Mem.Decode ownDeadU (.int 1 false) [.frag (.blk 2 0 .whole) 0] (ownPlaced 0x1234) (.int 0x34) :=
    .int (ints := [0x34]) (.fragDead (i := 0) (notLive_dead ownDeadU_blocks2 rfl)
      (.fresh ownDeadU_blocks2 rfl rfl ownU_deadAddr) .nil)
      (by rw [ownPlaced_intBytes]; decide)
  exact .mk (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl hd

/-- The read places block 2: it had no address, and has one after. -/
theorem dead_load_places : ownDeadU.blocks 2 = some deadU ∧ deadU.addr = none ∧
    (ownPlaced 0x1234).blocks 2 = some { deadU with addr := some 0x1234 } :=
  ⟨ownDeadU_blocks2, rfl, ownPlaced_blocks2 _⟩

theorem deadU_local : LocalNoVol ownDeadU 2 := fun blk h => by
  rw [ownDeadU_blocks2] at h; cases h
  exact Block.not_volatileAt_of_volFree (by decide +kernel)

/-- **The witness survives the placement.** -/
example : IR.NoVolHit (ownPlaced 0x1234) 2 0 4 := (deadU_local.hit 0 4).keep (VolKeep.load dead_load)

end

/-! ### A block with one volatile bit field in a byte

`SemTestsVolBits`' `struct B { unsigned f : 3; volatile unsigned g : 3; }`
(bits 0 to 2 and 3 to 5 of byte 0): byte 0 holds a volatile bit, so a
byte access of it is stuck (`¬ NoVolHit`), while byte 1 holds none
(`NoVolHit`), and its witness survives a store of the block's bytes,
which keeps its bit layout (`VolKeep.update`). -/

section
open SemTestsVolBits (vb compT)

/-- One block, a `struct B`. -/
def mB : Mem := SemTests.mem1 (vb 4 (compT 1))

theorem mB_hit0 : ¬ IR.NoVolHit mB 0 0 1 :=
  fun h => h _ rfl (Block.volBits_of_volAtB 0 3 (by decide) (by decide) (by decide) (by decide +kernel))

theorem mB_plain1 : IR.NoVolHit mB 0 1 1 := fun blk h => by
  simp only [mB, SemTests.mem1, ↓reduceIte, Option.some.injEq] at h; subst h
  exact Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **The plain byte's witness survives a store into the block**, of
byte 0 here, the layout unchanged. -/
example : IR.NoVolHit (mB.update 0 (Mem.setBytes (vb 4 (compT 1)) 0 [.int 5])) 0 1 1 :=
  mB_plain1.keep (VolKeep.update rfl rfl)

end

/-! ### `ovf_tail`'s store, hitting a volatile byte (coordinator ruling D3)

The concrete instance of the overflow builtin's store at `ovf_tail`:
`__builtin_add_overflow(1, 2, p)` with `int *p` (a typed node of a
function whose object is `p`, `Typed.node'`; of the slice,
`NodeInSlice`; lowered in the context `LowerTests.ctxP`), `p` (slot 0, block 1 in the activation `ap`, `atom`) pointing at
`v[1]` of `volatile int v[2]` (block 0 of `mem 8 seven vI2`). The lowered
code is `Overflow.sets`'s `set`s, here all run (`OvfDone` of every
temporary from 1, the value of `p` in temporary 0), then the store of the
result through `p`: an ordinary store, stuck on the hit (`NoVolHit`).
C's store is the ordinary access `OrdAccess.scalar` of `v[1]`'s bytes,
whose `NoVolHit` the stuck branch of `ovf_tail` takes from
`NodeEnv.volAcc` (ExprOverflow.lean, `VolAccAt.here`): here it hits, and
the redex is undefined (`RedUB.volObj`), so `VolAccAt`'s premise
`¬ RedUB` fails and the fact holds of this access. Every premise of
`ovf_tail` but `NodeEnv` is instantiated (`ovf_witness`); `NodeEnv`, of
the invariant, is a hypothesis (the witness is not built under `InvAt`). -/

namespace Ovf

open VerifiedCC.IR.Lc.LowerTests (readP ctxPv ctxP intPtrTy pos0)

def i1 : Ast.Expr := .mk (.intConst 1) intTy .rvalue pos0
def i2 : Ast.Expr := .mk (.intConst 2) intTy .rvalue pos0
def boolTy : QualType := .mk (.int .bool) {} none
def args : Array Ast.Expr := ⟨[i1, i2, readP]⟩
def node : ExprNode := .builtin (.overflow .add) args "__builtin_add_overflow" false

/-- The builtin with its operands evaluated: 1, 2 and `p = &v[1]`. -/
def red : RExpr := .op node boolTy [.val (.int 1) [], .val (.int 2) [], .val (.ptr (.blk 0 4 .whole)) []]

/-- The lowered operands: the constants, and `p`'s value in temporary 0. -/
def ea : Expr (.int .b32 true) := constOf .b32 true 1
def eb : Expr (.int .b32 true) := constOf .b32 true 2
def ep : Expr .ptr := .temp ⟨0⟩

/-- The lowered activation: `p` (`ctxP`'s slot 0) in block 1. -/
def Gp : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 1 else none }

/-- A C activation whose local `p` is block 1. -/
def ap : Act :=
  { unit := 0, fn := default, body := default, locals := fun x => if x = "p" then some 1 else none, va := none }

/-- `Gp`'s slots are `ap`'s locals, so `NodeEnv ctxP Gp L ap`'s
`AtomR` holds with `p` bound (round 2 P2: with no slot for `p`, it
forced `p` unbound). -/
theorem atom : AtomR ctxP Gp L ap where
  T := rfl
  LT := rfl
  enums := rfl
  va := rfl
  slot x s h := by
    simp only [ctxP] at h
    split at h
    · subst_vars; cases h; rfl
    · cases h
  sym g ln h := by cases h
  str s _ h := by
    simp only [ctxP] at h
    obtain ⟨i, hi, -⟩ := by simpa using h
    exact absurd hi (by simp [show (default : Lower.UnitView).strings = #[] from rfl])

/-- The temporaries: `p` in 0, the `set`s' values from 1. -/
def ρw : Cfg.Temps := fun x => if x.2.idx = 0 then .ptr (.blk 0 4 .whole) else .int (ovfVal .add 1 2 .b32 true (x.2.idx - 1))

theorem typed : Frontend.Typed.node' ctxPv boolTy node false = true := by decide

theorem inSlice : C.NodeInSlice L.target (L.enums ap.unit) node boolTy := ⟨_, _, rfl, rfl, rfl⟩

theorem target : C.ovfTarget args.toList = some (.int, intTy) := rfl

theorem sty {es : Array EnumInfo} : styOf? es ctxP.T intTy.ty false = some (.int .b32 true) := rfl

theorem align : C.alignOf ctxP.T ctxP.P.enums intTy.ty = some 4 := rfl

/-- `Overflow.sets`'s output, every `set` run. -/
theorem tail : ∃ es, Overflow.sets .add ea eb .b32 true 1 = some es ∧
    OvfTail Gp ρw .add 1 2 (.blk 0 4 .whole) 0 1 ea eb ep .b32 true es (ovfLen .add) ∧
    [Lc.Stmt.instr (.store ep (.temp (⟨1 + Overflow.rkOff .add⟩ : Temp (.int .b32 true))) 4)] =
      Overflow.setsFrom (1 + ovfLen .add) (es.drop (ovfLen .add)) ++
        [.instr (.store ep (.temp (⟨1 + Overflow.rkOff .add⟩ : Temp (.int .b32 true))) 4)] := by
  refine ⟨_, rfl, ⟨rfl, by omega, Nat.le_refl _, ?_, ?_, ?_, rfl, rfl, rfl, by unfold In64 M64; omega, by unfold In64 M64; omega, ?_⟩, rfl⟩
  · exact ReadsBelow.const
  · exact ReadsBelow.const
  · intro q hq; simp only [ep, Expr.temps, List.mem_singleton] at hq; subst hq; decide
  · intro j hj
    simp [ρw]

/-- The lowered store through `p` is stuck: `v[1]`'s bytes are volatile. -/
theorem store_stuck : CodeStuck Gp ρw (mem 8 seven vI2)
    (.instr (.store ep (.temp (⟨1 + Overflow.rkOff .add⟩ : Temp (.int .b32 true))) 4)) := by
  refine ⟨rfl, .inl ?_⟩
  rintro ⟨_, _, h⟩
  cases h with
  | store he _ hs hnv =>
    have hq : ep.eval Gp ρw = some (.ptr (.blk 0 4 .whole)) := rfl
    rw [hq] at he; cases he
    cases hs with
    | mk hr _ _ _ => cases hr; exact nload_hits hnv

/-- C's store is the ordinary access of `v[1]`'s bytes ... -/
theorem ord (a : Act) : OrdAccess ⟨L, a⟩ red (mem 8 seven vI2) 0 4 4 :=
  .scalar (c := .int 4 true) (al := 4) rfl rfl (by simp [C.EntryRead, red]) rfl (resolve4 (Nat.le_refl _)) (by vslice)

/-- ... which hits a volatile byte, and the redex is undefined. -/
theorem ub (a : Act) : RedUB ⟨L, a⟩ red (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel)) (by vslice)

/-- **`VolAccAt`'s fact holds of the store** (its premise `¬ RedUB`
fails), though the store hits. -/
theorem volAcc_here (a : Act) :
    (∀ b off n, OrdAccess ⟨L, a⟩ red (mem 8 seven vI2) b off n → ¬ RedUB ⟨L, a⟩ red (mem 8 seven vI2) →
      IR.NoVolHit (mem 8 seven vI2) b off n) ∧
    OrdAccess ⟨L, a⟩ red (mem 8 seven vI2) 0 4 4 ∧ ¬ IR.NoVolHit (mem 8 seven vI2) 0 4 4 :=
  ⟨fun _ _ _ _ hu => (hu (ub a)).elim, ord a, nload_hits⟩

/-- **The instance of `ovf_tail`**: every premise but the invariant's
`NodeEnv` is this example's, and its stuck branch makes the redex go
wrong. -/
theorem ovf_witness {a : Act} (henv : NodeEnv ctxP Gp L a red (mem 8 seven vI2)) :
    Wrongs L a red (mem 8 seven vI2) := by
  obtain ⟨es, -, hot, hc⟩ := tail
  exact (ovf_tail (Y := ctxPv) henv rfl inSlice typed target sty align hot hc).2 store_stuck

end Ovf

/-! ### A concrete `VolAccAt`, from the designation invariant

`volAccAt_of` (DesigAcc.lean, c-2a-ii) proves `VolAccAt` of a concrete
state, with no `VolAccAt` hypothesis: the link of no units (`srcL []`,
well formed: every field is about its symbols, and it has none), the
memory `memN` (block 0 plain `int`s, so D1 and `VolSyms` hold), an
activation with no local bindings (`ha`, which gives `LocalBinds`), and
a statement expression's `void` result (`SEForm`). -/

instance : Profiles ([] : List Program) := { profile := fun _ => Profile.base }

theorem memN_noVol : ∀ b blk, memN.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k := by
  intro b blk h
  simp only [memN] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    exact Block.not_volatileAt_of_volFree (by decide +kernel)
  · cases h

theorem syms_nil : (srcL ([] : List Program)).syms = [] := by decide

theorem wf_nil : (srcL ([] : List Program)).WF := by
  constructor <;> first | (simp [syms_nil]; done) | decide

example (a : Act) (ha : ∀ x, a.locals x = none) : VolAccAt (srcL []) a (.val .void []) memN :=
  volAccAt_of (fl := false) (vo := false) wf_nil (fun b blk _ hb _ => .inl (memN_noVol b blk hb))
    (fun b s h => by simp [syms_nil] at h) (fun b blk hb ⟨j, k, hv⟩ => absurd hv (memN_noVol b blk hb j k))
    (fun x b h => by simp [ha] at h) trivial trivial (.inr (.inr (.inr ⟨[], rfl⟩)))

/-! ### Local roots and entry reads (c-2a-iii-2d-2b-2)

Activation-backed fixtures for the local branch of the designation
invariant: a named volatile scalar local, a whole-array copy and a
named aggregate access to an automatic array, each with a plain or
zero-length control; `LocalMembersOK` across two bodies; `stmtReads`
finding an entry-shaped read; and `OrdAccess.scalar`'s exclusion of the
entry read, beside a cast-away-`volatile` read of the same bytes. -/

namespace LocalRoots

open VerifiedCC.C.SemTestsVolatile (vintTy vBlk vMem pVol bodyV actV entryRd entry_read aligned0)

abbrev LN : C.Linked := srcL ([] : List Program)
def lvar (t : QualType) : LocalVar := { name := "v", type := t, align := 4, loc := default }
def body (t : QualType) : FunctionBody := { params := #[], locals := #[lvar t], body := .block #[] #[] }
def act (t : QualType) : Act := { unit := 0, fn := default, body := body t, locals := fun x => if x = "v" then some 0 else none, va := none }
def eV (t : QualType) : Ast.Expr := .mk (.var (.local "v")) t .lvalue default

theorem autoVol_vint : AutoVolTy vintTy := by
  simp [AutoVolTy, vintTy, VerifiedCC.Frontend.Slice.sliceQualsAt, VerifiedCC.Frontend.Slice.intKindOk]

theorem binds (t : QualType) (h : TyNoVol (LN.comps 0) t ∨ AutoVolTy t) :
    LocalBinds LN (vMem t) (act t) := by
  intro x b hx
  simp only [act] at hx; split at hx <;> cases hx
  subst_vars
  exact ⟨_, lvar t, rfl, by simp [Act.localVar, act, body, lvar], rfl, h⟩

theorem syms_v : VolSyms LN (vMem vintTy) := by
  intro b blk hb _
  simp only [vMem] at hb; split at hb <;> cases hb
  exact ⟨.inr ⟨_, rfl, autoVol_vint, 4, rfl, Nat.le_refl _⟩, _, rfl, 4, rfl, Nat.le_refl _⟩

theorem decl_v : VolDeclOK (vMem vintTy) := by
  intro b blk O hb hO
  simp only [vMem] at hb; split at hb <;> cases hb
  cases hO; exact .inr (by decide)

theorem gtys (m : Mem) : GlobalTys LN m := fun b s h => by simp [syms_nil] at h

theorem pt_v (t : QualType) (B : FunctionBody) : SrcPT LN 0 B (exprMems (eV t)) (exprRefs (eV t)) [] :=
  ⟨by simp [eV, exprMems, nodeMems], by simp [eV, exprRefs, nodeRefs], by simp⟩

theorem root_v (t : QualType) : ∀ o, namedObj ⟨LN, act t⟩ (eV t) = some o →
    ∃ r, rootL (eV t) = some r ∧ varBlock LN (act t) r = some 0 :=
  fun _ _ => ⟨.local "v", rfl, rfl⟩

theorem hit_v : (vBlk vintTy).VolBits 0 4 (fun _ => 255) :=
  Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel)

/-- **A named scalar local root** (`volatile int v`, an automatic
object, bound to block 0 of its declared type): a hit makes `namedVol`'s
local case (`local_root_vol`) give the root a volatile type, from
`LocalBinds` and `VolSyms` alone. -/
example : ∃ T, NInv ⟨LN, act vintTy⟩ T (vintTy, true, false, fun _ => some (0, some 4)) ∧ hasVolatile T = true ∧
    (typeSize LN.target (LN.comps 0) (LN.enums 0) T).isSome = true :=
  namedVol wf_nil (gtys _) decl_v syms_v (binds _ (.inr autoVol_vint)) rfl hit_v (pt_v intTy _) (root_v _) rfl

/-- Its plain control (`int v`): the binding holds by `TyNoVol`, and the
block has no volatile bit, so no access to it hits. -/
example : LocalBinds LN (vMem intTy) (act intTy) ∧ ∀ off n, ¬ (vBlk intTy).VolBits off n (fun _ => 255) :=
  ⟨binds _ (.inl (VolFree.tyNoVol_noComp (by decide) (by decide))), fun _ _ => Block.not_volBits_of_volFree (by decide) _ _ _⟩

def vArr : QualType := SemTests.fxArr vintTy 2
def iArr : QualType := SemTests.fxArr intTy 2
def actA (t : QualType) : Act := act t

theorem autoVol_vArr : AutoVolTy vArr := by
  simp [AutoVolTy, vArr, SemTests.fxArr, vintTy, VerifiedCC.Frontend.Slice.sliceQualsAt, VerifiedCC.Frontend.Slice.intKindOk]

theorem bindsA (t : QualType) (h : TyNoVol (LN.comps 0) t ∨ AutoVolTy t) :
    LocalBinds LN (mem 8 seven (SemTests.fixTy t)) (act t) := by
  intro x b hx
  simp only [act] at hx; split at hx <;> cases hx
  subst_vars
  exact ⟨_, lvar t, rfl, by simp [Act.localVar, act, body, lvar], rfl, h⟩

theorem symsA : VolSyms LN (mem 8 seven vI2) := by
  intro b blk hb _
  simp only [mem] at hb; split at hb <;> cases hb
  exact ⟨.inr ⟨_, rfl, autoVol_vArr, 8, rfl, Nat.le_refl _⟩, _, rfl, 8, rfl, Nat.le_refl _⟩

theorem declA : VolDeclOK (mem 8 seven vI2) := by
  intro b blk O hb hO
  simp only [mem] at hb; split at hb <;> cases hb
  cases hO; exact .inr (by decide)

theorem hitA : (blk 8 seven vI2).VolBits 0 8 (fun _ => 255) :=
  Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel)

/-- **A whole-array copy** of `volatile int v[2]` (8 bytes at offset 0,
named by `v`, whose designation is not itself volatile: the qualifier is
on the elements, C17 6.7.3p10): `hN_scalar` gives the range branch, the
array's one volatile range covering the copy. -/
example : ∃ r ∈ volRanges LN.target (LN.comps 0) (LN.enums 0) (8 - 0) vArr,
    (blk 8 seven vI2).VolBits (max (r.1 + 0) 0) (min (r.2 + 0) (0 + 8) - max (r.1 + 0) 0) (fun _ => 255) :=
  (hN_scalar (by decide) wf_nil (gtys _) declA symsA (bindsA _ (.inr autoVol_vArr)) rfl hitA (pt_v vArr _) (root_v _)
    vArr false false (fun _ => some (0, some 8)) 0 (some 8) rfl rfl (Nat.le_refl _) (by simp [blk]) (by decide)).resolve_left
    (fun h => nomatch h.1)

/-- Its zero-length control: a copy of no bytes has no hit, so
`hN_scalar` (which takes `0 < n` and a hit) has nothing to show. -/
example : ¬ (blk 8 seven vI2).VolBits 0 0 (fun _ => 255) := fun ⟨_, _, h1, h2, _⟩ => by omega

/-- **A named aggregate access to an automatic array** (`hN_agg`): the
designation's flag is false and the array's element qualifier
(`arrayQuals`) is volatile. -/
example : (arrayQuals vArr).volatile = true :=
  (hN_agg wf_nil (gtys _) declA symsA (bindsA _ (.inr autoVol_vArr)) rfl hitA (pt_v vArr _) (root_v _)
    vArr false false (fun _ => some (0, some 8)) 0 (some 8) rfl rfl (Nat.le_refl _) (by simp [blk]) (by decide)).resolve_left
    Bool.false_ne_true

/-- Its plain control (`int v[2]`): the element qualifier is not
volatile, the binding holds by `TyNoVol`, and no access hits. -/
example : (arrayQuals iArr).volatile = false ∧ LocalBinds LN (mem 8 seven (SemTests.fixTy iArr)) (act iArr) ∧
    ∀ off n, ¬ (blk 8 seven (SemTests.fixTy iArr)).VolBits off n (fun _ => 255) :=
  ⟨by decide, bindsA _ (.inl (VolFree.tyNoVol_noComp (by decide) (by decide))), fun _ _ => Block.not_volBits_of_volFree (by decide) _ _ _⟩
def xVar (t : QualType) : LocalVar := { name := "x", type := t, align := 4, loc := default }
def yVar (t : QualType) : LocalVar := { name := "y", type := t, align := 4, loc := default }
def bodyX (tx ty : QualType) : FunctionBody := { params := #[], locals := #[xVar tx, yVar ty], body := .block #[] #[] }
def sTy : QualType := .mk (.composite 0) {} none
def opX : Ast.Expr := .mk (.var (.local "x")) sTy .lvalue default
def memX : Ast.Expr := .mk (.member opX 0 0) intTy .lvalue default

/-- `x.f`'s member operand is `x`. -/
example : exprMems memX = [opX] := by simp [memX, opX, exprMems, nodeMems]
/-- **`LocalMembersOK` is per body**: the operand `x` fails it in a body
declaring `volatile int x` ... -/
example : ¬ LocalMembersOK (bodyX vintTy intTy) opX := fun h =>
  absurd (h "x" rfl (xVar vintTy) (by simp [bodyX]) rfl) (by decide)
/-- ... and holds in one declaring a plain `x`, whatever its other locals
(the control `volatile int y`). -/
example : LocalMembersOK (bodyX intTy vintTy) opX := by
  intro x hx v hv hn
  simp only [opX, rootL, Option.some.injEq, VarRef.local.injEq] at hx
  subst hx
  simp [bodyX] at hv
  rcases hv with rfl | rfl
  · decide
  · simp [yVar] at hn

/-- **`stmtReads` finds an entry-shaped read**: `volEntry`'s own
initialisation of the volatile parameter `b` (`paramRead`) reads `b` at
its type without `volatile`, so a body holding it fails `StmtPT`
(`LocalNoEntryRead`); a read at `b`'s declared type is the control. -/
def sEntry : Stmt := .init "b" #[.store #[] (paramRead pVol)]
def sDecl : Stmt := .init "b" #[.store #[] (.mk (.conv .lvalue (.mk (.var (.local "b")) vintTy .lvalue default) false false []) intTy .rvalue default)]
def eRd : Ast.Expr := .mk (.var (.local "b")) (.mk vintTy.ty { vintTy.quals with volatile := false } vintTy.written) .lvalue pVol.var.loc
example : eRd ∈ stmtReads sEntry ∧ ¬ LocalNoEntryRead bodyV eRd :=
  ⟨by simp [sEntry, eRd, stmtReads, stepArrReads, stepListReads, paramRead, exprReads, nodeReads, pVol],
   fun h => h _ _ _ _ rfl pVol (by simp [bodyV]) rfl rfl rfl⟩
example : ¬ StmtPT LN 0 bodyV sEntry := fun h =>
  h.2.2 eRd (by simp [sEntry, eRd, stmtReads, stepArrReads, stepListReads, paramRead, exprReads, nodeReads, pVol]) _ _ _ _ rfl pVol
    (by simp [bodyV]) rfl rfl rfl
example : StmtPT LN 0 bodyV sDecl := by
  refine ⟨by simp [sDecl, stmtMems, stepArrMems, stepListMems, exprMems, nodeMems],
    by simp [sDecl, stmtRefs, stepArrRefs, stepListRefs, exprRefs, nodeRefs], ?_⟩
  intro e he x t c l hx p hp hn hv ht
  simp [sDecl, stmtReads, stepArrReads, stepListReads, exprReads, nodeReads] at he
  subst he; cases hx
  simp [bodyV] at hp; rcases hp with rfl | rfl
  · revert hn; decide
  · have := congrArg (fun q : QualType => q.quals.volatile) ht; revert this; decide

/-- **`OrdAccess.scalar` excludes the entry read**: no `OrdAccess` is the
entry read of the volatile parameter `b` (`entryRd`), which C performs
silently (`entry_read_not_volObj`) ... -/
example : ∀ b off n, ¬ OrdAccess ⟨L, actV⟩ entryRd (mem 8 seven vI2) b off n := by
  intro b off n h
  cases h with
  | scalar _ _ hne => exact hne entry_read
  | agg ha _ _ hk => simp [C.accessed, entryRd] at ha; obtain ⟨-, rfl, -⟩ := ha; cases hk
  | copy hr => cases hr
  | va hr => cases hr
  | vaCopy hr => cases hr
  | vaArg hr => cases hr
/-- ... while a cast-away-`volatile` read of the same bytes is one. -/
def castRd : RExpr := .op (.conv .lvalue (lv intTy) false false []) intTy [.loc (.blk 0 0 .whole) []]
example : OrdAccess ⟨L, actV⟩ castRd (mem 8 seven vI2) 0 0 4 :=
  .scalar (c := .int 4 true) (al := 4) rfl rfl (by simp [C.EntryRead, castRd, lv]) rfl
    (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) (by vslice)

end LocalRoots

end VerifiedCC.Proof.Lower.VolAccessTests
