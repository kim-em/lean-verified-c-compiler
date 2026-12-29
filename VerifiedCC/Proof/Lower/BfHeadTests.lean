/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsBitfields
import VerifiedCC.Proof.Lower.BfHead
import VerifiedCC.Proof.Lower.BfReadBack
import VerifiedCC.C.VolChecks
import VerifiedCC.Proof.Lower.ExprOwn

/-!
# Concrete fixtures of the bit-field load and store heads (BF-4b-iii-d)

docs/design/BITFIELDS.md, BF-4b-iii-d: the lemmas that `head_bfload`
(BF-4b-iii-a) and `head_bfassign` (BF-4b-iii-b) rest on, applied to
concrete states, each premise proved for that state (by computation,
inversion of the semantics' relations, or the C fixtures' own facts),
with the concrete outcome: the IR temporary's value, the memory, the
footprint, C's reduction or C going wrong. These are `step_bfload`, `bfload_sim`,
`red_bfLoad_inv`, `bfstore_sim`, `red_bfAssign_inv`, `bfreadback_sim`,
`bfreadback_det` and `head_valBfRead`. The heads themselves (their
`AtomR`, `GRAt`, `TRAt` and `MLAt`) are not instantiated here; BF-5's
admission runs them through compiled programs.

The C fixtures are `VerifiedCC.C.SemTestsBitfields`': `s` is a
`struct S1` (block 0) whose field 0 is `int a:3` (`bfA`) and field 1
`unsigned b:5` (`bfB`), in byte 0. The lowered designator is
temporary 0, holding `s`'s address. L7 is about `SemTestsR3`'s fragment
memory (an `int` block), with no `struct S1`.

Where a lemma's conclusion is C's step or C going wrong (`CUm`), a
fixture states the branch that holds; it excludes the other only where
that is C's catch-up (`NoRedAt`: nothing in the expression steps), not
where it is C going wrong, which would need every undefined case
(`RedUB`) refuted.

* Loads: L1 `s.a` beside a volatile object, L2 a signed read, L3 an
  indeterminate read, L4 an ambiguous pointer's commit, L5 a fragment
  exposure, L6 the wrong cases (null, dead, short, a clashing
  footprint), L7 positive witnesses for `SemTestsBitfields`' fragment
  reads and write.
* Stores: S1 a defined store with its read-back, S2 C rejecting a
  `bfstore` that steps, S3 the stuck store (null, dead, short,
  read-only, volatile), S4 the read-back's premises from C's write.
-/

namespace VerifiedCC.Proof.Lower.BfHeadTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.SemTests (T intTy blk0 mem1)
open VerifiedCC.C.SemTestsBitfields (X P sE fE bfL ex memB blkB gccS1 bfA bfB cs s1Members bfAt bfRead_ints uintTy
  afterStore undefMem noConflict_nil volIntTy bfRead_det_ints allInts bf_indet_read)

/-! ### The setting -/

/-- The lowering's context of `X`'s unit. -/
def EX : ECtx := { T := T, P := P.view, slotOf := fun _ => none }

theorem hcs : X.L.comps X.act.unit = EX.P.composites := rfl

theorem accA : bfAcc T #[] cs 0 0 intTy false false = some (bfA, 16, .b32, true) := by decide
theorem accB : bfAcc T #[] cs 0 1 uintTy false false = some (bfB, 16, .b32, false) := by decide

/-- The lowered activation: no symbols, no slots. -/
def G : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }
/-- The temporaries: the field's pointer `q` in temporary 0. -/
def ρq (q : C.Ptr) : Cfg.Temps := fun x => if x.2.idx = 0 then .ptr q else .undef
/-- The lowered designator: temporary 0. -/
def p0 : Expr .ptr := .temp ⟨0⟩
theorem p0_eval (q : C.Ptr) : p0.eval G (ρq q) = some (.ptr q) := rfl

/-- `s`, block 0. -/
def q0 : C.Ptr := .blk 0 0 .whole
/-- The `bfload` of `s.a` into temporary 1. -/
def t1 : Temp (.int .b32 true) := ⟨1⟩
def ldA : Instr := .bfload t1 p0 bfA 16
/-- C's load of `s.a`, its designator at `q` with footprint `fp`. -/
def ldC (q : C.Ptr) (fp : C.Footprint := []) : C.RExpr :=
  .op (.conv .lvalue (fE 0 0 intTy) false false []) intTy [bfL 0 0 intTy q fp]

theorem volFree_B (bs : List Nat) (w : Bool) : (blkB bs w).volFree = true := by
  cases w
  · exact (by decide : (blkB [] false).volFree = true)
  · exact (by decide : (blkB [] true).volFree = true)

/-- A `struct S1` object holding no volatile bit. -/
theorem noVol_B (bs : List Nat) (w : Bool) (off n : Nat) : NoVolHit (memB bs w) 0 off n :=
  NoVolHit.of_none fun blk h j k => by
    simp only [memB, VerifiedCC.C.SemTests.mem1, ↓reduceIte, Option.some.injEq] at h; subst h
    exact C.Block.not_volatileAt_of_volFree (volFree_B bs w) j k

theorem resolve0 {m : C.Mem} {sz b o} (h : m.Resolve (m.norm q0) sz 1 b o) : b = 0 ∧ o = 0 := by
  cases h; exact ⟨rfl, rfl⟩

/-! ### Expressions in which nothing steps -/

open VerifiedCC.Proof.CStep in
/-- No redex of `e` (at any position, `Plug` or `PlugRet`) steps in `m`. -/
def NoRedAt (m : C.Mem) (e : C.RExpr) : Prop :=
  ∀ r r' e' m', (C.Plug e r r' e' ∨ C.PlugRet e r r' e') → ¬ C.Red X r m r' m'

theorem noRedAt_loc {m : C.Mem} {q : C.Ptr} {fp : C.Footprint} : NoRedAt m (.loc q fp) := by
  rintro r r' e' m' (h | h) hr <;> cases h <;> cases hr

theorem noRedAt_val {m : C.Mem} {v : C.Val} {fp : C.Footprint} : NoRedAt m (.val v fp) := by
  rintro r r' e' m' (h | h) hr <;> cases h <;> cases hr

theorem noRedAt_op {m : C.Mem} {n ty kids} (hw : ∀ r' m', ¬ C.Red X (.op n ty kids) m r' m')
    (hk : ∀ k ∈ kids, NoRedAt m k) : NoRedAt m (.op n ty kids) := by
  rintro r r' e' m' (h | h) hr
  · cases h with
    | here => exact hw _ _ hr
    | kid hi h' => exact hk _ (List.mem_of_getElem? hi) _ _ _ _ (.inl h') hr
  · cases h with
    | here => exact hw _ _ hr
    | kid hi h' => exact hk _ (List.mem_of_getElem? hi) _ _ _ _ (.inr h') hr

/-- A settled bit-field designator does not step (its access does). -/
theorem noRed_desig {c i : Nat} {bty : QualType} {q : C.Ptr} {fp m r' m'} :
    ¬ C.Red X (.op (.bitField sE c i) bty [.loc q fp]) m r' m' := by
  intro h
  cases h <;> simp_all [C.storeLhs]

theorem noRedAt_desig {m : C.Mem} {c i : Nat} {bty : QualType} {q : C.Ptr} {fp} :
    NoRedAt m (.op (.bitField sE c i) bty [.loc q fp]) :=
  noRedAt_op (fun _ _ => noRed_desig) (by simp only [List.mem_singleton]; rintro _ rfl; exact noRedAt_loc)

open VerifiedCC.Proof.CStep in
/-- Where nothing steps, C stays where it is. -/
theorem noRedAt_rstar {m m₁ : C.Mem} {e e₁ : C.RExpr} (h : NoRedAt m e) (hs : RStar X.L X.act e m e₁ m₁) :
    e₁ = e ∧ m₁ = m := by
  cases hs with
  | refl => exact ⟨rfl, rfl⟩
  | step h₁ _ => obtain ⟨r, r', hp, -, hr⟩ := h₁; exact (h _ _ _ _ (.inl hp) hr).elim

open VerifiedCC.Proof.CStep in
/-- Where nothing steps, C does not catch up to a value. -/
theorem noRedAt_rstarB {m m' : C.Mem} {e : C.RExpr} {v fp} (h : NoRedAt m e) (he : ∀ v fp, e ≠ .val v fp) :
    ¬ RStarB X.L X.act e m (.val v fp) m' := by
  rintro ⟨x₁, m₁, hs, hx⟩
  obtain ⟨rfl, rfl⟩ := noRedAt_rstar h hs
  rcases hx with ⟨rfl, -⟩ | ⟨r, r', hp, hr⟩
  · exact he _ _ rfl
  · unfold C.PlugRed at hp
    split at hp
    · exact h _ _ _ _ (.inr hp) hr
    · exact h _ _ _ _ (.inl hp) hr

/-! ### L1: `s.a` beside a volatile object

Block 1 is a `volatile int`; `s` (block 0) holds GCC's `g1`, `a` = −1.
The volatile condition holds by `NoVolHit` of `s`'s bytes alone. -/

def vBlk : C.Block := blk0 (X.L.declTy 0 volIntTy) 4 4 (.object true) .unit none false

def mV (bs : List Nat) : C.Mem :=
  { memB bs with blocks := fun b => if b = 0 then some (blkB bs) else if b = 1 then some vBlk else none, next := 2 }

theorem vBlk_vol : vBlk.VolBits 0 4 (fun _ => 255) := C.Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)

theorem noVol_V (bs : List Nat) (off n : Nat) : NoVolHit (mV bs) 0 off n :=
  NoVolHit.of_none fun blk h j k => by
    simp only [mV, ↓reduceIte, Option.some.injEq] at h; subst h
    exact C.Block.not_volatileAt_of_volFree (volFree_B bs true) j k

theorem bfAtV (bs : List Nat) : C.BFAt (X.L.comps X.act.unit) (mV bs) 0 0 q0 bfA 0 0 :=
  ⟨s1Members[0]!, 16, .int, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩

/-- **L1.** Block 1 of the memory is the volatile one; the volatile
condition holds (`NoVolHit` of `s`'s bytes); the lowered `bfload` reads
−1 into temporary 1 and keeps the memory (`bfload_sim`); `step_bfload`'s
outcome (`CUm`) holds of that step, and its catch-up branch does: C's
`Red.bfLoad` gives −1, which temporary 1 holds; every step of the
`bfload` is this one. -/
theorem load_volNeighbour :
    (mV gccS1).blocks 1 = some vBlk ∧ vBlk.VolBits 0 4 (fun _ => 255) ∧
    BfLoadVolOK X.L X.act G (ρq q0) (mV gccS1) sE 0 0 (.loc q0 []) p0 bfA ∧
    InstrStep G (ρq q0) ldA (mV gccS1) ((ρq q0).set ⟨_, t1⟩ (.int (-1))) (mV gccS1) ∧
    CUm X.L X.act G ((ρq q0).set ⟨_, t1⟩ (.int (-1))) (ldC q0) (mV gccS1) (mV gccS1) (some ⟨.int .b32 true, .temp t1⟩) ∧
    (VerifiedCC.Proof.CStep.RStarB X.L X.act (ldC q0) (mV gccS1) (.val (.int (-1)) (C.bfFoot bfA false 0 0)) (mV gccS1) ∧
      ValR G ((ρq q0).set ⟨_, t1⟩ (.int (-1))) (.int (-1)) (some ⟨.int .b32 true, .temp t1⟩)) ∧
    ∀ ρ' m', InstrStep G (ρq q0) ldA (mV gccS1) ρ' m' → ρ' = (ρq q0).set ⟨_, t1⟩ (.int (-1)) ∧ m' = mV gccS1 := by
  have hrd : ((mV gccS1).commit q0 true).BFRead bfA 0 0 (mV gccS1) (.int (-1)) := bfRead_ints rfl rfl (by decide)
  have hst := bfload_sim accA (bfAtV gccS1) (noVol_V gccS1 _ _) hrd (p0_eval q0) t1
  refine ⟨rfl, vBlk_vol, fun q _ b o _ hq hat => ?_, hst,
    step_bfload (X := EX) hcs ⟨.int, rfl⟩ accA (.inl ⟨q0, [], .refl, rfl⟩) (.temp (by decide)) hst,
    ⟨VerifiedCC.Proof.CStep.RStarB.red (C.Red.bfLoad (bty := intTy) rfl (bfAtV gccS1) (by decide) hrd),
      eval_temp_set, TyOK.int (by decide)⟩, fun ρ' m' h => ?_⟩
  · cases hq; obtain ⟨_, _, _, _, _, _, _, hr⟩ := hat; obtain ⟨rfl, rfl⟩ := resolve0 hr
    exact .inl (noVol_V gccS1 _ _)
  · cases h with
    | bfload _ _ hp hr _ hrd' =>
      cases hp; obtain ⟨rfl, rfl⟩ := resolve0 hr
      obtain ⟨rfl, rfl⟩ := bfRead_det_ints (blk := blkB gccS1) rfl rfl hrd'
      exact ⟨rfl, rfl⟩

theorem bfAtB (bs : List Nat) (w : Bool) : C.BFAt (X.L.comps X.act.unit) (memB bs w) 0 0 q0 bfA 0 0 :=
  bfAt 0 0 bfA s1Members[0]! .int bs w rfl rfl rfl rfl

/-- The `bfload` of `s.a` from `memB bs`, its bytes integers: one step,
to the field's value, the memory kept. -/
theorem ldA_det {bs : List Nat} {ρ' m'} (ha : allInts (C.Mem.bfBytes (blkB bs) bfA 0) = true)
    (h : InstrStep G (ρq q0) ldA (memB bs) ρ' m') :
    ρ' = (ρq q0).set ⟨_, t1⟩ (C.bfVal bfA ((memB bs).intBytes (C.Mem.bfBytes (blkB bs) bfA 0))) ∧ m' = memB bs := by
  cases h with
  | bfload _ _ hp hr _ hrd' =>
    cases hp; obtain ⟨rfl, rfl⟩ := resolve0 hr
    obtain ⟨rfl, rfl⟩ := bfRead_det_ints (blk := blkB bs) rfl ha hrd'
    exact ⟨rfl, rfl⟩

/-! ### L2: a signed read

`a` holding `101₂` reads −3, in the IR temporary and in C. -/

/-- **L2.** -/
theorem load_signed :
    InstrStep G (ρq q0) ldA (memB [5]) ((ρq q0).set ⟨_, t1⟩ (.int (-3))) (memB [5]) ∧
    C.Red X (ldC q0) (memB [5]) (.val (.int (-3)) (C.bfFoot bfA false 0 0)) (memB [5]) ∧
    ∀ ρ' m', InstrStep G (ρq q0) ldA (memB [5]) ρ' m' → ρ' = (ρq q0).set ⟨_, t1⟩ (.int (-3)) ∧ m' = memB [5] := by
  have hrd : ((memB [5]).commit q0 true).BFRead bfA 0 0 (memB [5]) (.int (-3)) := bfRead_ints rfl rfl (by decide)
  exact ⟨bfload_sim accA (bfAtB [5] true) (noVol_B _ _ _ _) hrd (p0_eval q0) t1,
    C.Red.bfLoad (bty := intTy) rfl (bfAtB [5] true) (by decide) hrd, fun ρ' m' h => ldA_det rfl h⟩

/-! ### L3: an indeterminate read

`s`'s bytes indeterminate (`undefMem`): the `bfload` and C's
`Red.bfLoad` both give `.undef`, the memory kept. Temporary 1 holds 7
before the load, so the load does write it. -/

theorem noVol_U (off n : Nat) : NoVolHit undefMem 0 off n :=
  NoVolHit.of_none fun blk h j k => by
    simp only [undefMem, VerifiedCC.C.SemTests.mem1, ↓reduceIte, Option.some.injEq] at h; subst h
    exact C.Block.not_volatileAt_of_volFree (by decide) j k

theorem bfAtU : C.BFAt (X.L.comps X.act.unit) undefMem 0 0 q0 bfA 0 0 :=
  ⟨s1Members[0]!, 16, .int, rfl, rfl, rfl, rfl,
    .blk rfl rfl rfl (by simp [blk0]) (fun _ _ => Nat.mod_one _)⟩

/-- Temporary 0 holds `s`'s address, temporary 1 the sentinel 7. -/
def ρ7 : Cfg.Temps := (ρq q0).set ⟨_, t1⟩ (.int 7)

/-- **L3.** -/
theorem load_undef :
    (Expr.temp t1).eval G ρ7 = some (.int 7) ∧
    InstrStep G ρ7 ldA undefMem (ρ7.set ⟨_, t1⟩ .undef) undefMem ∧
    (Expr.temp t1).eval G (ρ7.set ⟨_, t1⟩ .undef) = some .undef ∧
    C.Red X (ldC q0) undefMem (.val .undef (C.bfFoot bfA false 0 0)) undefMem := by
  have hrd : (undefMem.commit q0 true).BFRead bfA 0 0 undefMem .undef := bf_indet_read
  exact ⟨rfl, bfload_sim accA bfAtU (noVol_U _ _) hrd rfl t1, eval_temp_set,
    C.Red.bfLoad (bty := intTy) rfl bfAtU (by decide) hrd⟩

/-! ### L4: an ambiguous pointer's commit

`q` is ambiguous between the `int` block 0 and `s`, block 1 (one past
the first, the start of the second, both alive): the access resolves it
to block 1 at offset 0, and both the `bfload` and C read through
`Mem.commit q true`, which records the choice. -/

def iBlk : C.Block := blk0 (X.L.declTy 0 intTy) 4 4 (.object true) .unit none false

def mA : C.Mem :=
  { blocks := fun b => if b = 0 then some iBlk else if b = 1 then some (blkB gccS1) else none, next := 2, clock := 1,
    retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def qA : C.Ptr := .amb 0 1 0 .whole

theorem bfAtA : C.BFAt (X.L.comps X.act.unit) mA 0 0 qA bfA 1 0 :=
  ⟨s1Members[0]!, 16, .int, rfl, rfl, rfl, rfl, .amb rfl rfl rfl (by simp [blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩

theorem noVol_A (off n : Nat) : NoVolHit mA 1 off n :=
  NoVolHit.of_none fun blk h j k => by
    simp [mA] at h; subst h
    exact C.Block.not_volatileAt_of_volFree (volFree_B gccS1 true) j k

/-- **L4.** Both read −1 from block 1, to the committed memory, in which
the choice is recorded (`choiceOf 0 = some true`) and was not before. -/
theorem load_amb_commit :
    mA.choiceOf 0 = none ∧ (mA.commit qA true).choiceOf 0 = some true ∧
    InstrStep G (ρq qA) ldA mA ((ρq qA).set ⟨_, t1⟩ (.int (-1))) (mA.commit qA true) ∧
    C.Red X (ldC qA) mA (.val (.int (-1)) (C.bfFoot bfA false 1 0)) (mA.commit qA true) := by
  have hrd : (mA.commit qA true).BFRead bfA 1 0 (mA.commit qA true) (.int (-1)) := bfRead_ints rfl rfl (by decide)
  exact ⟨rfl, rfl, bfload_sim accA bfAtA (noVol_A _ _) hrd (p0_eval qA) t1,
    C.Red.bfLoad (bty := intTy) rfl bfAtA (by decide) hrd⟩

/-! ### L5: a fragment exposure

`s`'s byte 0 is the low byte of a pointer to the `int` block 1, placed
at `0x7ffffffc`: `a` reads `100₂`, −4, and the read exposes block 1, in
the IR as in C. -/

def tgtP : C.Block := { (VerifiedCC.C.SemTestsR3.tgtBlk) with addr := some 0x7FFFFFFC }

def blkF : C.Block := { blkB [] with contents := fun j => if j = 0 then .frag (.blk 1 0 .whole) 0 else .int 0 }

def mF : C.Mem :=
  { memB [] with blocks := fun b => if b = 0 then some blkF else if b = 1 then some tgtP else none, next := 2 }

/-- `mF` with block 1 exposed. -/
def mF₂ : C.Mem := mF.update 1 { tgtP with exposed := true }

theorem expose_F : C.Mem.ExposeFrags mF (C.Mem.bfBytes blkF bfA 0) mF₂ := by
  show C.Mem.ExposeFrags mF [.frag (.blk 1 0 .whole) 0] mF₂
  exact .fragLive ⟨tgtP, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil

theorem bfAtF : C.BFAt (X.L.comps X.act.unit) mF 0 0 q0 bfA 0 0 :=
  ⟨s1Members[0]!, 16, .int, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkF, blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩

theorem noVol_F (off n : Nat) : NoVolHit mF 0 off n :=
  NoVolHit.of_none fun blk h j k => by
    simp only [mF, ↓reduceIte, Option.some.injEq] at h; subst h
    exact C.Block.not_volatileAt_of_volFree (by decide) j k

/-- **L5.** Block 1 was not exposed and is after the read. -/
theorem load_frag_expose :
    (∃ blk, mF.blocks 1 = some blk ∧ blk.exposed = false) ∧ (∃ blk, mF₂.blocks 1 = some blk ∧ blk.exposed = true) ∧
    InstrStep G (ρq q0) ldA mF ((ρq q0).set ⟨_, t1⟩ (.int (-4))) mF₂ ∧
    C.Red X (ldC q0) mF (.val (.int (-4)) (C.bfFoot bfA false 0 0)) mF₂ := by
  have hrd : (mF.commit q0 true).BFRead bfA 0 0 mF₂ (.int (-4)) :=
    (show C.bfVal bfA (mF₂.intBytes (C.Mem.bfBytes blkF bfA 0)) = .int (-4) by decide) ▸ .mk rfl expose_F
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, bfload_sim accA bfAtF (noVol_F _ _) hrd (p0_eval q0) t1,
    C.Red.bfLoad (bty := intTy) rfl bfAtF (by decide) hrd⟩

/-! ### L6: the wrong cases

A null pointer, a dead `s`, and a pointer 8 bytes into `s` (too short
for the 16-byte structure): the `bfload` has no step, and C's settled
load has no step either, so it is undefined (`RedUB.bitField`), and C
goes wrong (`Wrongs`: `head_bfload`'s stuck explanation). A clashing
footprint (the unsettled write of `s.a++` in the designator's): the
`bfload` steps, and nothing in C's expression steps (`NoRedAt`), so
`step_bfload`'s catch-up branch fails and its outcome is C going wrong. -/

theorem noRed_load {m : C.Mem} {q : C.Ptr} (h : ¬ ∃ b o, C.BFAt (X.L.comps X.act.unit) m 0 0 q bfA b o) :
    ¬ ∃ r' m', C.Red X (ldC q) m r' m' := by
  rintro ⟨r', m', hr⟩
  obtain ⟨bf', b, o, -, hat, -, -⟩ := red_bfLoad_inv hr
  obtain ⟨mb, sz, k, hm, hbf, hk, hsz, hres⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf
  exact h ⟨b, o, _, sz, k, hm, rfl, hk, hsz, hres⟩

theorem wrongs_load {m : C.Mem} {q : C.Ptr} (h : ¬ ∃ b o, C.BFAt (X.L.comps X.act.unit) m 0 0 q bfA b o) :
    Wrongs X.L X.act (ldC q) m :=
  Wrongs.of_ub (.bitField .refl (.load rfl rfl) (noRed_load h))

def memD : C.Mem := mem1 { blkB gccS1 with alive := false }

def fpClash : C.Footprint := C.bfFoot bfA false 0 0 ++ C.bfFoot bfA true 0 0

theorem noRed_clashLd : ¬ ∃ r' m', C.Red X (ldC q0 fpClash) (memB gccS1) r' m' := by
  rintro ⟨r', m', hr⟩
  obtain ⟨bf', b, o, -, hat, hcl, -⟩ := red_bfLoad_inv hr
  obtain ⟨mb, _, _, hm, hbf, _, _, hres⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf; cases hres
  exact hcl (by decide)

/-- **L6.** -/
theorem load_wrong :
    ((¬ ∃ ρ' m', InstrStep G (ρq (.addr 0)) ldA (memB gccS1) ρ' m') ∧ Wrongs X.L X.act (ldC (.addr 0)) (memB gccS1)) ∧
    ((¬ ∃ ρ' m', InstrStep G (ρq q0) ldA memD ρ' m') ∧ Wrongs X.L X.act (ldC q0) memD) ∧
    ((¬ ∃ ρ' m', InstrStep G (ρq (.blk 0 8 .whole)) ldA (memB gccS1) ρ' m') ∧
      Wrongs X.L X.act (ldC (.blk 0 8 .whole)) (memB gccS1)) ∧
    (InstrStep G (ρq q0) ldA (memB gccS1) ((ρq q0).set ⟨_, t1⟩ (.int (-1))) (memB gccS1) ∧
      (¬ ∃ r' m', C.Red X (ldC q0 fpClash) (memB gccS1) r' m') ∧ Wrongs X.L X.act (ldC q0 fpClash) (memB gccS1)) := by
  have hrd : ((memB gccS1).commit q0 true).BFRead bfA 0 0 (memB gccS1) (.int (-1)) := bfRead_ints rfl rfl (by decide)
  have hst := bfload_sim accA (bfAtB gccS1 true) (noVol_B _ _ _ _) hrd (p0_eval q0) t1
  have hnr : NoRedAt (memB gccS1) (ldC q0 fpClash) :=
    noRedAt_op (fun r' m' h => noRed_clashLd ⟨_, _, h⟩) (by simp only [bfL, List.mem_singleton]; rintro _ rfl; exact noRedAt_desig)
  have hcu : CUm X.L X.act G ((ρq q0).set ⟨_, t1⟩ (.int (-1))) (ldC q0 fpClash) (memB gccS1) (memB gccS1)
      (some ⟨.int .b32 true, .temp t1⟩) :=
    step_bfload (X := EX) hcs ⟨.int, rfl⟩ accA (.inl ⟨q0, _, .refl, rfl⟩) (.temp (by decide)) hst
  refine ⟨⟨?_, wrongs_load ?_⟩, ⟨?_, wrongs_load ?_⟩, ⟨?_, wrongs_load ?_⟩, hst, noRed_clashLd,
    hcu.resolve_left fun ⟨_, _, hs, _⟩ => noRedAt_rstarB hnr (fun _ _ h => nomatch h) hs⟩
  · rintro ⟨ρ', m', h⟩; cases h with | bfload _ _ hp hr => cases hp; cases hr
  · rintro ⟨b, o, _, _, _, _, _, _, _, hr⟩; cases hr
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr =>
      cases hp; cases hr with | blk hb ha => simp [memD, VerifiedCC.C.SemTests.mem1] at hb; subst hb; cases ha
  · rintro ⟨b, o, _, _, _, _, _, _, _, hr⟩
    cases hr with | blk hb ha => simp [memD, VerifiedCC.C.SemTests.mem1] at hb; subst hb; cases ha
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr =>
      cases hp; cases hr with
      | blk hb _ _ hle => simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb; simp [blkB, blk0] at hle
  · rintro ⟨b, o, _, sz, _, _, _, _, hsz, hr⟩
    have e : C.compSize (X.L.comps X.act.unit) 0 = some 16 := rfl
    rw [e] at hsz; cases hsz
    cases hr with
    | blk hb _ _ hle => simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb; simp [blkB, blk0] at hle

/-! ### L7: the fragment reads of `SemTestsBitfields`, not vacuous

`SemTestsBitfields.bf_read_frag` and `bf_write_frag` say what every read
or write of `fragMem₁`'s byte gives; these are reads and a write that
exist. -/

open VerifiedCC.C.SemTestsR3 (fragMem fragMem₁ fragMem₂ fragBlk) in
theorem expose_frag (bf : BitFieldLayout) (h : C.Mem.bfBytes fragBlk bf 0 = [.frag (.blk 1 0 .whole) 0]) :
    C.Mem.ExposeFrags fragMem₁ (C.Mem.bfBytes fragBlk bf 0) fragMem₂ := by
  rw [h]
  exact .fragLive ⟨_, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil

open VerifiedCC.C.SemTestsR3 (fragMem fragMem₁ fragMem₂ fragBlk) in
/-- **L7.** -/
theorem frag_witnesses :
    C.Mem.BFRead fragMem₁ bfA 0 0 fragMem₂ (.int (-4)) ∧ C.Mem.BFRead fragMem₁ bfB 0 0 fragMem₂ (.int 31) ∧
      ∃ m', C.Mem.BFWrite fragMem₁ bfB 0 0 0 m' :=
  ⟨(show C.bfVal bfA (fragMem₂.intBytes (C.Mem.bfBytes fragBlk bfA 0)) = .int (-4) by decide) ▸
      .mk rfl (expose_frag bfA rfl),
   (show C.bfVal bfB (fragMem₂.intBytes (C.Mem.bfBytes fragBlk bfB 0)) = .int 31 by decide) ▸
      .mk rfl (expose_frag bfB rfl),
   ⟨_, .mk (fill := [0]) rfl (expose_frag bfB rfl) rfl rfl⟩⟩

/-! ### The stores

`s.a = <r>`: the lowered `bfstore` through temporary 0 of the value in
temporary 2, then the read-back `bfload` into temporary 4. -/

section Stores
open VerifiedCC.C.SemTestsBitfields (bf_assign_wraps bf_readonly_ub)

/-- Temporary 0 holds `q`, temporary 2 the value `v`. -/
def ρv (q : C.Ptr) (v : C.Val) : Cfg.Temps := fun x => if x.2.idx = 0 then .ptr q else if x.2.idx = 2 then v else .undef
def t2 : Temp (.int .b32 true) := ⟨2⟩
def t4 : Temp (.int .b32 true) := ⟨4⟩
def stA : Instr := .bfstore p0 (.temp t2) bfA 16 false
def rbA : Instr := .bfload t4 p0 bfA 16

theorem p0_evalv (q : C.Ptr) (v : C.Val) : p0.eval G (ρv q v) = some (.ptr q) := rfl
theorem t2_eval (q : C.Ptr) (v : C.Val) : (Expr.temp t2).eval G (ρv q v) = some v := rfl

/-- C's store `s.a = <r>` of the value `z`, the right operand's
footprint `f₂`. -/
def stC (r : Ast.Expr) (q : C.Ptr) (z : Int) (f₂ : C.Footprint := []) : C.RExpr :=
  .op (.assign (fE 0 0 intTy) r) intTy [bfL 0 0 intTy q, .val (.int z) f₂]

def five : Ast.Expr := ex (.intConst 5) intTy

theorem wr_B (bs : List Nat) : (blkB bs).BFWritable bfA 0 := by
  exact (show (blkB [] true).BFWritable bfA 0 by bf_writable)

theorem bfWrite_B (bs : List Nat) (z : Int) (h : allInts (C.bfKept bfA 0 (C.Mem.bfBytes (blkB bs) bfA 0)) = true) :
    ((memB bs).commit q0 true).BFWrite bfA 0 0 z (afterStore bs bfA z [0]) :=
  .mk rfl (VerifiedCC.C.SemTestsBitfields.exposeFrags_ints _ _ h) rfl rfl

/-- C's store `s.a = <r>` has no reduction in `m` when its designator
resolves to no `struct S1` (no `C.BFAt`). -/
theorem noRed_store {r : Ast.Expr} {m : C.Mem} {q : C.Ptr} {z f₂}
    (h : ¬ ∃ b o, C.BFAt (X.L.comps X.act.unit) m 0 0 q bfA b o) : ¬ ∃ r' m', C.Red X (stC r q z f₂) m r' m' := by
  rintro ⟨r', m', hr⟩
  obtain ⟨bf', b, o, -, hat, -⟩ := red_bfAssign_inv hr
  obtain ⟨mb, sz, k, hm, hbf, hk, hsz, hres⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf
  exact h ⟨b, o, _, sz, k, hm, rfl, hk, hsz, hres⟩

theorem wrongs_store {r : Ast.Expr} {m : C.Mem} {q : C.Ptr} {z f₂}
    (h : ¬ ∃ b o, C.BFAt (X.L.comps X.act.unit) m 0 0 q bfA b o) : Wrongs X.L X.act (stC r q z f₂) m :=
  Wrongs.of_ub (.bitField .refl (.assign rfl rfl) (noRed_store h))

/-! ### S1: a defined store

`s.a = 5` stores −3: 5 does not fit the signed 3-bit field, and the
model converts it as GCC does, modulo 8 (C17 6.3.1.3p3 makes the result
implementation-defined, or a signal; `bfWrap`); the `bfstore` writes
C's memory; C's value is −3; the read-back is pending, and reads −3 in the
written memory, keeping it (`bfreadback_sim`, `bfreadback_det`). -/

/-- **S1.** -/
theorem store_defined :
    InstrStep G (ρv q0 (.int 5)) stA (memB gccS1) (ρv q0 (.int 5)) (afterStore gccS1 bfA 5 [0]) ∧
    C.Red X (stC five q0 5) (memB gccS1) (.val (.int (-3)) (C.bfFoot bfA true 0 0)) (afterStore gccS1 bfA 5 [0]) ∧
    (∀ r' m', C.Red X (stC five q0 5) (memB gccS1) r' m' → r' = .val (.int (-3)) (C.bfFoot bfA true 0 0)) ∧
    InstrStep G (ρv q0 (.int 5)) rbA (afterStore gccS1 bfA 5 [0])
      ((ρv q0 (.int 5)).set ⟨_, t4⟩ (.int (-3))) (afterStore gccS1 bfA 5 [0]) ∧
    ∀ ρ' m', InstrStep G (ρv q0 (.int 5)) rbA (afterStore gccS1 bfA 5 [0]) ρ' m' →
      ρ' = (ρv q0 (.int 5)).set ⟨_, t4⟩ (.int (-3)) ∧ m' = afterStore gccS1 bfA 5 [0] := by
  have hw := bfWrite_B gccS1 5 rfl
  refine ⟨bfstore_sim accA (bfAtB gccS1 true) rfl (wr_B gccS1) (noVol_B _ _ _ _) hw (p0_evalv q0 _) (t2_eval q0 _) (.inl rfl),
    bf_assign_wraps.1, fun r' m' h => ?_, bfreadback_sim accA (bfAtB gccS1 true) (noVol_B _ _ _ _) hw (p0_evalv q0 _) t4,
    fun ρ' m' h => bfreadback_det accA (bfAtB gccS1 true) (noVol_B _ _ _ _) hw (p0_evalv q0 _) t4 h⟩
  obtain ⟨bf', b, o, -, hat, -, -, -, -, -, -, rfl⟩ := red_bfAssign_inv h
  obtain ⟨mb, _, _, hm, hbf, _, _, hres⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf; cases hres
  rfl

/-! ### S2: C rejects a `bfstore` that steps

`s.a = x` with `double x = 8.0` (`int a:3`; the right operand converted
to `int` on assignment, `fltRi`): the conversion gives 8, which the
field does not hold, so the store is undefined (C17 6.3.1.4p1); the IR
stores `8 mod 8`. `s.a = s.a++` with `a` holding 1: the right operand
has given 1 and left `a` holding 2 (byte 0 `58`), its write to `a`
unsettled; that write clashes with the store (C17 6.5p2), and the IR
stores 1. In both C has no reduction and goes wrong. -/

def fltRi : Ast.Expr :=
  ex (.conv .assign (ex (.var (.local "x")) (.mk (.float .double) {} none)) false false []) intTy

/-- `s` after `s.a++` from 1: `a` holds 2. -/
def bs58 : List Nat := 58 :: gccS1.tail

theorem noRed_flt : ¬ ∃ r' m', C.Red X (stC fltRi q0 8) (memB gccS1) r' m' := by
  rintro ⟨r', m', h⟩
  obtain ⟨bf', b, o, -, hat, -, -, hfl, -⟩ := red_bfAssign_inv h
  obtain ⟨mb, _, _, hm, hbf, _, _, _⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf
  exact absurd (hfl rfl) (by decide)

theorem noRed_clashSt : ¬ ∃ r' m', C.Red X (stC (ex (.intConst 1) intTy) q0 1 fpClash) (memB bs58) r' m' := by
  rintro ⟨r', m', h⟩
  obtain ⟨bf', b, o, -, hat, -, -, -, -, -, hcl, -⟩ := red_bfAssign_inv h
  obtain ⟨mb, _, _, hm, hbf, _, _, hres⟩ := hat
  have e : C.memberOf (X.L.comps X.act.unit) 0 0 = some s1Members[0]! := rfl
  obtain rfl := Option.some.inj (e.symm.trans hm); cases hbf; cases hres
  exact hcl (by decide)

/-- **S2.** -/
theorem store_rejected :
    (InstrStep G (ρv q0 (.int 8)) stA (memB gccS1) (ρv q0 (.int 8)) (afterStore gccS1 bfA 8 [0]) ∧
      (¬ ∃ r' m', C.Red X (stC fltRi q0 8) (memB gccS1) r' m') ∧ Wrongs X.L X.act (stC fltRi q0 8) (memB gccS1)) ∧
    (InstrStep G (ρv q0 (.int 1)) stA (memB bs58) (ρv q0 (.int 1)) (afterStore bs58 bfA 1 [0]) ∧
      (¬ ∃ r' m', C.Red X (stC (ex (.intConst 1) intTy) q0 1 fpClash) (memB bs58) r' m') ∧
      Wrongs X.L X.act (stC (ex (.intConst 1) intTy) q0 1 fpClash) (memB bs58)) :=
  ⟨⟨bfstore_sim accA (bfAtB gccS1 true) rfl (wr_B gccS1) (noVol_B _ _ _ _) (bfWrite_B gccS1 8 rfl) (p0_evalv q0 _)
      (t2_eval q0 _) (.inl rfl), noRed_flt, Wrongs.of_ub (.bitField .refl (.assign rfl rfl) noRed_flt)⟩,
    bfstore_sim accA (bfAtB bs58 true) rfl (wr_B bs58) (noVol_B _ _ _ _) (bfWrite_B bs58 1 rfl) (p0_evalv q0 _)
      (t2_eval q0 _) (.inl rfl), noRed_clashSt, Wrongs.of_ub (.bitField .refl (.assign rfl rfl) noRed_clashSt)⟩

/-! ### S3: the stuck store

A null, dead, short or read-only destination: the `bfstore` has no step,
and C's store none either, so it is undefined (`RedUB.bitField`). A
`volatile struct S1` object (through a non-volatile designator): C's
store steps, but the `bfstore` is stuck on its `NoVolHit`, and C has the
access undefined (`RedUB.volBitField`: the access touches a volatile
object, `C.BFTouch`). -/

theorem stuck_null (m : C.Mem) (v : C.Val) : ¬ ∃ ρ' m', InstrStep G (ρv (.addr 0) v) stA m ρ' m' := by
  rintro ⟨ρ', m', h⟩; cases h with | bfstore _ hp _ _ hr => cases hp; cases hr

def blkVS : C.Block := { blkB gccS1 with ty := X.L.declTy 0 (.mk (.composite 0) { volatile := true } none) }
def memVS : C.Mem := mem1 blkVS

theorem bfAtVS : C.BFAt (X.L.comps X.act.unit) memVS 0 0 q0 bfA 0 0 :=
  ⟨s1Members[0]!, 16, .int, rfl, rfl, rfl, rfl, .blk rfl rfl rfl (by simp [blkVS, blkB, blk0]) (fun _ _ => Nat.mod_one _)⟩

theorem touchVS : C.BFTouch X sE 0 0 blkVS bfA 0 :=
  C.Block.volBits_of_volAtB 0 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem volHitVS : ¬ NoVolHit memVS 0 (0 + C.bfCoverOff bfA) (C.bfCoverLen bfA) :=
  fun h => h blkVS rfl (C.Block.volBits_255 0 (by decide) (by decide) (by decide +kernel))

/-- **S3.** -/
theorem store_stuck :
    ((¬ ∃ ρ' m', InstrStep G (ρv (.addr 0) (.int 5)) stA (memB gccS1) ρ' m') ∧
      Wrongs X.L X.act (stC five (.addr 0) 5) (memB gccS1)) ∧
    ((¬ ∃ ρ' m', InstrStep G (ρv q0 (.int 5)) stA memD ρ' m') ∧ Wrongs X.L X.act (stC five q0 5) memD) ∧
    ((¬ ∃ ρ' m', InstrStep G (ρv (.blk 0 8 .whole) (.int 5)) stA (memB gccS1) ρ' m') ∧
      Wrongs X.L X.act (stC five (.blk 0 8 .whole) 5) (memB gccS1)) ∧
    ((¬ ∃ ρ' m', InstrStep G (ρv q0 (.int 5)) stA (memB gccS1 false) ρ' m') ∧
      Wrongs X.L X.act (stC five q0 5) (memB gccS1 false)) ∧
    ((¬ ∃ ρ' m', InstrStep G (ρv q0 (.int 5)) stA memVS ρ' m') ∧ (∃ r' m', C.Red X (stC five q0 5) memVS r' m') ∧
      C.RedUB X (stC five q0 5) memVS) := by
  refine ⟨⟨stuck_null _ _, wrongs_store ?_⟩, ⟨?_, wrongs_store ?_⟩, ⟨?_, wrongs_store ?_⟩, ⟨?_, Wrongs.of_ub bf_readonly_ub⟩,
    ⟨?_, ⟨_, _, C.Red.bfAssign (bty := intTy) rfl bfAtVS rfl (by bf_writable) (by decide) noConflict_nil
      (.mk (fill := [0]) rfl (VerifiedCC.C.SemTestsBitfields.exposeFrags_ints _ _ rfl) rfl rfl) (by decide)⟩,
     .volBitField rfl rfl bfAtVS rfl touchVS (.assign rfl rfl)⟩⟩
  · rintro ⟨b, o, _, _, _, _, _, _, _, hr⟩; cases hr
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfstore _ hp _ _ hr =>
      cases hp; cases hr with | blk hb ha => simp [memD, VerifiedCC.C.SemTests.mem1] at hb; subst hb; cases ha
  · rintro ⟨b, o, _, _, _, _, _, _, _, hr⟩
    cases hr with | blk hb ha => simp [memD, VerifiedCC.C.SemTests.mem1] at hb; subst hb; cases ha
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfstore _ hp _ _ hr =>
      cases hp; cases hr with
      | blk hb _ _ hle => simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb; simp [blkB, blk0] at hle
  · rintro ⟨b, o, _, sz, _, _, _, _, hsz, hr⟩
    have e : C.compSize (X.L.comps X.act.unit) 0 = some 16 := rfl
    rw [e] at hsz; cases hsz
    cases hr with
    | blk hb _ _ hle => simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb; simp [blkB, blk0] at hle
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfstore _ hp _ _ hr hb hw =>
      cases hp; obtain ⟨rfl, rfl⟩ := resolve0 hr
      simp [memB, VerifiedCC.C.SemTests.mem1] at hb; subst hb
      simp [blkB, blk0, C.Block.BFWritable, C.Block.WritableAt, C.Block.isWritable] at hw
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfstore _ hp _ _ hr _ _ hnv =>
      cases hp; obtain ⟨rfl, rfl⟩ := resolve0 hr
      exact volHitVS hnv

/-! ### S4: the read-back's premises, from C's write

From S1's `Mem.BFWrite`, with the access's facts (`bfAcc`, `C.BFAt`,
`NoVolHit`, the pointer's temporary), the premises of `MRAt.valBfRead`:
every step of the read-back keeps the memory and puts −3 in its
temporary; a step exists; −3 fits. The read-back's head
(`head_valBfRead`) then holds of C's value −3 with the store's
footprint. -/

/-- **S4.** -/
theorem readBack_head :
    (∀ ρ' m', InstrStep G (ρv q0 (.int 5)) rbA (afterStore gccS1 bfA 5 [0]) ρ' m' →
      m' = afterStore gccS1 bfA 5 [0] ∧ (Expr.temp t4).eval G ρ' = some (.int (-3))) ∧
    HeadOKAt X.L X.act EX G (ρv q0 (.int 5)) (afterStore gccS1 bfA 5 [0]) false (.val (.int (-3)) (C.bfFoot bfA true 0 0))
      4 (.instr rbA) [] (some ⟨.int .b32 true, .temp t4⟩) 5 := by
  have hw := bfWrite_B gccS1 5 rfl
  have hst : ∀ ρ' m', InstrStep G (ρv q0 (.int 5)) rbA (afterStore gccS1 bfA 5 [0]) ρ' m' →
      m' = afterStore gccS1 bfA 5 [0] ∧ (Expr.temp t4).eval G ρ' = some (.int (-3)) := fun ρ' m' h => by
    obtain ⟨rfl, rfl⟩ := bfreadback_det accA (bfAtB gccS1 true) (noVol_B _ _ _ _) hw (p0_evalv q0 _) t4 h
    exact ⟨rfl, eval_temp_set⟩
  exact ⟨hst, head_valBfRead (x := 4) (y := 4) hst
    ⟨_, _, bfreadback_sim accA (bfAtB gccS1 true) (noVol_B _ _ _ _) hw (p0_evalv q0 _) t4⟩
    (.int (by decide)) (by omega) (by omega) (by omega)⟩

end Stores

end VerifiedCC.Proof.Lower.BfHeadTests
