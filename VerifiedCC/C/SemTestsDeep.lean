/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Proof.CStep.EraseMarks
import VerifiedCC.Proof.CStep.Snap
import VerifiedCC.C.SemTestsMainArgv
import VerifiedCC.C.SemTestsDeepTactics
import VerifiedCC.C.SemTestsVolInherit

/-!
# Tests: running out of address space (issue #309)

See `Block.Fits`, `Mem.Consistent`, `Mem.Placement` and `Mem.ValidAddr`
(docs/C-SEMANTICS.md, *Lazy addresses* and *Restrictions*, 1).

* any depth: `deep_places`, `deep_recursion_places` (through
  `Proof.CStep.alloc_consistent`; placement witnesses, not executions of
  `AllocLocals`: issue #350) and `params_place_beyond` (not a full boot,
  #350);
* revealed addresses: `reveal_below_bound`, `ptrToInt_below_bound`.

The mutants are listed in docs/design/MUTATIONS.md.
-/

namespace VerifiedCC.C.SemTestsDeep

open VerifiedCC.C.Mem

/-! ### Allocation at any depth -/

/-- A link of no units, for the declared type of `stack`'s objects. -/
def LDeep : Linked := { target := .x86_64_linux, profile := fun _ => Profile.base, units := [] }

/-- The declared types of the hand-built objects below, chosen to fit
their sizes and contents: `char`, `char[n]`, `void *`, `long` and
`long double`. -/
def dChar : LeanCFrontend.Ast.QualType := .mk (.int .char) {} none
def dBytes (n : Nat) : LeanCFrontend.Ast.QualType := .mk (.array dChar (.fixed n)) {} none
def dPtr : LeanCFrontend.Ast.QualType := .mk (.pointer (.mk .void {} none)) {} none
def dLong : LeanCFrontend.Ast.QualType := .mk (.int .long) {} none
def dLdbl : LeanCFrontend.Ast.QualType := .mk (.float .longDouble) {} none

/-- `n` four-byte objects, aligned to 4, as the `int x;` of `n` frames of
a recursion, each of declared type `int`. -/
def stack : Nat → Mem
  | 0 => Mem.empty
  | n + 1 => ((stack n).alloc 4 4 (LDeep.declTy 0 (.mk (.int .int) {} none)) (.object true) .unit false).1

theorem stack_next : ∀ n, (stack n).next = n
  | 0 => rfl
  | n + 1 => by simp [stack, Mem.alloc, stack_next n]

theorem stack_constraints : ∀ n, (stack n).constraints = []
  | 0 => rfl
  | n + 1 => by simp [stack, Mem.alloc, Mem.update, stack_constraints n]

theorem stack_bounded : ∀ n b, (stack n).next ≤ b → (stack n).blocks b = none
  | 0, _, _ => rfl
  | n + 1, b, h => by
    have h' : (stack n).next + 1 ≤ b := h
    have hne : b ≠ (stack n).next := Nat.ne_of_gt h'
    simp only [stack, Mem.alloc, Mem.update, hne, ↓reduceIte]
    exact stack_bounded n b (Nat.le_of_succ_le h')

/-- **`stack n` has a placement for every `n`** (through
`Proof.CStep.alloc_consistent`). -/
theorem deep_places : ∀ n, ∃ pl, Mem.Consistent (stack n) pl
  | 0 => by
    refine ⟨fun _ => 0, fun _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ h => ?_⟩ <;> simp [stack, Mem.empty] at h
  | n + 1 => by
    obtain ⟨pl, hc⟩ := deep_places n
    obtain ⟨pl', hc', -⟩ := Proof.CStep.alloc_consistent (size := 4) (align := 4) (ty := LDeep.declTy 0 (.mk (.int .int) {} none)) (k := .object true) (o := .unit) (rl := false)
      hc (stack_bounded n) (by decide) (by decide)
      (fun c hc => by rw [stack_constraints n] at hc; cases hc)
    exact ⟨pl', hc'⟩

/-- **`2 ^ 50` four-byte objects (`stack`) have a placement**, more bytes
than lie below the bound. A placement witness only: not an execution of
`AllocLocals`, and not example B (issue #350). -/
theorem deep_recursion_places : (∃ pl, Mem.Consistent (stack (2 ^ 50)) pl) ∧
    Mem.addrBound < 4 * (stack (2 ^ 50)).next := by
  refine ⟨deep_places _, ?_⟩
  rw [stack_next]; decide

/-- **One four-byte allocation beside `SemTestsMainArgv.mFill` has a
placement** (see `mFill` for its blocks), above the bound. It tests that
premise of `BindParams` only, for one allocation; not a full boot (issue
#350). -/
theorem params_place_beyond (s : List (BitVec 8)) (hs : s.length = 2 ^ 47 - 19)
    (ty : DeclTy) (k : BlockKind) (o : Owner) (rl : Bool) :
    ∃ pl, Mem.Consistent ((SemTestsMainArgv.mFill s).alloc 4 4 ty k o rl).1 pl ∧
      Mem.addrBound ≤ pl (SemTestsMainArgv.mFill s).next := by
  open SemTestsMainArgv in
  have hb : ∀ b, (mFill s).next ≤ b → (mFill s).blocks b = none := fun b hb => by
    have h3 : 3 ≤ b := hb
    rcases b with _ | _ | _ | b
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · simp [mFill, Mem.allocArg, Mem.update, mF0]
  open SemTestsMainArgv in
  obtain ⟨pl, hc, hx, -⟩ := Proof.CStep.alloc_consistent (o := o) (ty := ty) (k := k) (rl := rl) (size := 4) (align := 4)
    (mFill_consistent s hs) hb (by decide) (by decide)
    (fun c hc => by simp [mFill, Mem.allocArg, Mem.update, mF0] at hc)
  refine ⟨pl, hc, ?_⟩
  have h2 : ∃ blk, (SemTestsMainArgv.mFill s).blocks 2 = some blk ∧ blk.size = 16 := by
    simp [SemTestsMainArgv.mFill, Mem.allocArg, Mem.update, SemTestsMainArgv.mF0]
  obtain ⟨blk, h2, hsz⟩ := h2
  have hx' : pl 3 = 4 * (Proof.CStep.placedEnd (SemTestsMainArgv.mFill s) SemTestsMainArgv.plFill 3 + 1) := hx
  have := Proof.CStep.le_placedEnd (pl := SemTestsMainArgv.plFill) h2 (n := 3) (by decide)
  show Mem.addrBound ≤ pl 3
  rw [hx']
  simp [SemTestsMainArgv.plFill, hsz] at this
  simp only [Mem.addrBound]
  omega

/-! ### Revealed addresses keep the bound -/

/-- **In a memory with a consistent placement, a revealed block ends at
or below the bound** (see `Mem.Consistent`, `Mem.Reveal`). -/
theorem reveal_below_bound {m m' : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {a : Nat}
    (hc : Mem.Consistent m pl) (hb : m.blocks b = some blk) (h : m.Reveal b m' a) :
    a + blk.size ≤ Mem.addrBound := by
  cases h with
  | known hb' _ ha =>
    rw [hb] at hb'; cases hb'
    exact Proof.CStep.fit_of_consistent hc hb ha
  | fresh hb' _ _ hv =>
    rw [hb] at hb'; cases hb'
    exact hv.2.2.1

/-- **In a memory with a consistent placement, a block pointer's
`PtrToInt` result is at most the bound** (see `Mem.Consistent`,
`Mem.PtrToInt`), one past the end included (C17 6.5.6p8); for the
x86-64 `InRange`, see `SemTestsR3.long_ptrToInt_defined`. -/
theorem ptrToInt_below_bound {m m' : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {off : Nat}
    {v : BitVec 64} (hc : Mem.Consistent m pl) (hb : m.blocks b = some blk) (h : m.PtrToInt (.blk b off .whole) m' v) :
    ∃ a, v = BitVec.ofNat 64 (a + off) ∧ a + blk.size ≤ Mem.addrBound ∧ a + off ≤ Mem.addrBound := by
  cases h with
  | blk hb' hoff he =>
    rw [hb] at hb'; cases hb'
    cases he with
    | mk hr _ =>
      have h := reveal_below_bound hc hb hr
      exact ⟨_, rfl, h, Nat.le_trans (Nat.add_le_add_left hoff _) h⟩

/-! ### No address left: restriction 1 (b) -/

/-- A revealed block filling `[1, 2 ^ 47)`. -/
def fullBlk : Block :=
  { size := Mem.addrBound - 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes (Mem.addrBound - 1)) }

/-- A live one-byte object, not revealed. -/
def oneBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dChar }

def mFullR : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk else if b = 1 then some oneBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **`mFullR` has a placement, but `oneBlk` has no `Mem.Reveal`**
(restriction 1 (b)). -/
theorem reveal_full_none : (∃ pl, Mem.Consistent mFullR pl) ∧ ¬ ∃ m' a, mFullR.Reveal 1 m' a := by
  refine ⟨⟨fun b => if b = 0 then 1 else Mem.addrBound, ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_,
    fun c hc => by simp [mFullR] at hc⟩⟩, ?_⟩
  · rcases b with _ | _ | b <;> simp [mFullR] at hb <;> subst hb <;>
      simp [fullBlk, oneBlk, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;> simp [mFullR] at hb hb' hne <;> subst hb hb' <;>
      simp [fullBlk, oneBlk, Mem.addrBound]
  · rintro ⟨m', a, h⟩
    cases h with
    | known hb _ ha => simp [mFullR] at hb; subst hb; cases ha
    | fresh hb _ _ hv =>
      simp [mFullR] at hb; subst hb
      obtain ⟨-, h0, h1, hd, -⟩ := hv
      have := hd 0 fullBlk 1 (by decide) rfl rfl trivial
      simp [fullBlk, oneBlk, Mem.addrBound] at h1 this
      omega

/-- A live `volatile int`, not revealed. -/
def vIntBlk : Block :=
  { oneBlk with size := 4, align := 4, ty := LDeep.declTy 0 (.mk (.int .int) { volatile := true } none) }

/-- A live `volatile int` (block 1, `vIntBlk`), not revealed, beside `fullBlk`. -/
def mFullV : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk
      else if b = 1 then some vIntBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- In `mFullV`, block 1, whatever its bytes, cannot be revealed (the
reveal cause of `init_zero_vol_full_ub`). -/
theorem mFullV_no_reveal (bs : List AByte) :
    ¬ ∃ m₁ base, (mFullV.update 1 (Mem.setBytes vIntBlk 0 bs)).Reveal 1 m₁ base := by
  rintro ⟨m₁, base, h⟩
  cases h with
  | known hb _ ha => simp [mFullV, Mem.update] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFullV, Mem.update] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have := hd 0 fullBlk 1 (by decide) (by simp [mFullV, Mem.update]) rfl trivial
    simp [fullBlk, vIntBlk, Mem.setBytes, Mem.addrBound] at h1 this
    omega

/-- **`Step.initZeroVolUB`'s witness**, in `mFullV` (restriction 1 (b)). -/
theorem init_zero_vol_full_ub (E : EnvSpec) (log : List Event) (rest : List LeanCFrontend.Ast.InitStep) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step (SemTestsMainArgv.LAV) E log (.stmt .null (.initRest 1 SemTestsMainArgv.volIntTy (.zero #[] :: rest) k) a stk mFullV)
      none .wrong := by
  refine .initZeroVolUB rfl (.inl rfl) (fun h => (h : False)) rfl rfl rfl (by decide) rfl
    (fun h => by cases h) (mFullV_no_reveal _)

/-- A live `volatile struct pt` (16 bytes, `SemTestsVolInherit.vptTy`),
not revealed. -/
def vPtBlk : Block :=
  { oneBlk with size := 16, align := 8, ty := SemTestsCompLit.LS.declTy 0 SemTestsVolInherit.vptTy }

/-- `vPtBlk` (block 1) beside `fullBlk`. -/
def mFullS : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk
      else if b = 1 then some vPtBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- In `mFullS`, block 1, whatever its bytes, cannot be revealed. -/
theorem mFullS_no_reveal (off : Nat) (bs : List AByte) :
    ¬ ∃ m₁ base, (mFullS.update 1 (Mem.setBytes vPtBlk off bs)).Reveal 1 m₁ base := by
  rintro ⟨m₁, base, h⟩
  cases h with
  | known hb _ ha => simp [mFullS, Mem.update] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFullS, Mem.update] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have := hd 0 fullBlk 1 (by decide) (by simp [mFullS, Mem.update]) rfl trivial
    simp [fullBlk, vPtBlk, oneBlk, Mem.setBytes, Mem.addrBound] at h1 this
    omega

/-- **`Step.initZeroVolUB`'s witness for an inherited qualifier**: the
zero of the omitted `long y` of `volatile struct pt s`, whose own type
has no qualifier (`volAbove`), with no address left for `s`
(restriction 1 (b)). -/
theorem init_zero_inherited_full_ub (E : EnvSpec) (log : List Event) (rest : List LeanCFrontend.Ast.InitStep)
    (k : Cont) (stk : List Frame) :
    Step SemTestsCompLit.LS E log (.stmt .null (.initRest 1 SemTestsVolInherit.vptTy (.zero #[.member 0 2] :: rest) k)
      SemTestsVolInherit.act stk mFullS) none .wrong :=
  .initZeroVolUB (off := 8) (sty := SemTestsStructs.longTy) (n := 8) rfl (.inr rfl) (fun h => (h : False)) rfl rfl
    rfl (by decide) rfl (fun h => by cases h) (mFullS_no_reveal _ _)

/-! ### The other fallbacks of a failed placement (issue #309) -/

/-- Every `Mem.RevealMore` from `mFullR` is `mFullR`. -/
theorem revealMore_full {m₀ : Mem} : Mem.RevealMore mFullR m₀ → m₀ = mFullR := by
  suffices ∀ m m₀, Mem.RevealMore m m₀ → m = mFullR → m₀ = mFullR from fun h => this _ _ h rfl
  intro m m₀ h
  induction h with
  | refl => exact id
  | @step _ _ _ b _ hr _ ih =>
    intro he; subst he; apply ih
    cases hr with
    | known => rfl
    | fresh hb hal hn hv =>
      rcases b with _ | _ | b
      · simp [mFullR] at hb; subst hb; cases hn
      · exact absurd ⟨_, _, .fresh hb hal hn hv⟩ reveal_full_none.2
      · simp [mFullR] at hb
  | dead hr _ ih =>
    intro he; subst he; apply ih
    cases hr with
    | @fresh b _ _ _ _ hb hal _ _ =>
      rcases b with _ | _ | b <;> simp [mFullR] at hb <;> subst hb <;> simp [fullBlk, oneBlk] at hal
    | _ => rfl

/-- `mFullR` has no `RevealMore` to an `AllPlaced` memory. -/
theorem full_not_placed : ¬ ∃ m₀, Mem.RevealMore mFullR m₀ ∧ m₀.AllPlaced := by
  rintro ⟨m₀, hr, hp⟩
  rw [revealMore_full hr] at hp
  have := hp 1 oneBlk rfl
  simp [oneBlk] at this

/-- **`Step.asmS0PlaceUB`'s witness**, in `mFullR` (restriction 1 (b)). -/
theorem asm_s0_place_ub (L : Linked) (E : EnvSpec) (log : List Event) (info : LeanCFrontend.Ast.AsmInfo)
    (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.stmt (.asm info #[] #[]) k a stk mFullR) none .wrong :=
  .asmS0PlaceUB rfl full_not_placed

/-- An `int` rvalue input, and a `void` one. -/
def asmIntIn : LeanCFrontend.Ast.Expr := .mk (.intConst 0) SemTests.intTy .rvalue default
def asmVoidIn : LeanCFrontend.Ast.Expr := .mk (.intConst 0) (.mk .void {} none) .rvalue default

/-- **`Step.asmPlaceUB`'s witness**, in `mFullR` (restriction 1 (b)): a
synthetic continuation with one finished `int` input. -/
theorem asm_place_ub (L : Linked) (E : EnvSpec) (log : List Event) (info : LeanCFrontend.Ast.AsmInfo)
    (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.expr (.val (.int 0) []) (.asmOp info #[] #[asmIntIn] [none] 0) k a stk mFullR) none .wrong :=
  .asmPlaceUB (rs := [.val (.int 0) []]) rfl rfl
    (by intro it hit; simp [asmItems] at hit; subst hit
        exact ⟨fun h => by simp [AsmItem.regOut] at h, fun _ => rfl,
          fun ⟨_, h⟩ => by rcases h with h | ⟨_, _, h⟩ <;> cases h⟩)
    (by intro i j it jt _ _ _ _ _ _ _ _ _ _ _ _ hne hi hj
        rcases i with _ | _ <;> rcases j with _ | _ <;> simp_all [asmItems])
    (full_not_placed)

/-- `[some r] = rs.map some` gives `rs = [r]`. -/
theorem rs_single {r : RExpr} {rs : List RExpr} (h : [some r] = rs.map some) : rs = [r] := by
  rcases rs with _ | ⟨_, _ | _⟩ <;> simp at h; subst h; rfl

/-- **Negative for `Step.asmPlaceUB`'s `AsmItemsOK` premise**, in
`mFullR` (mutant `rf-asmplace-itemsok`). -/
theorem asm_place_refused_not_ub (L : Linked) (E : EnvSpec) (log : List Event) (info : LeanCFrontend.Ast.AsmInfo)
    (k : Cont) (a : Act) (stk : List Frame) :
    ¬ Step L E log (.expr (.val (.int 0) []) (.asmOp info #[] #[asmVoidIn] [none] 0) k a stk mFullR) none .wrong := by
  intro h
  cases h with
  | asmPlaceUB _ hrs hok =>
    obtain rfl := rs_single hrs
    have hl : asmItems info #[] #[asmVoidIn] [.val (.int 0) []] =
        [⟨false, false, false, asmVoidIn.ty, .val (.int 0) [], lvRepr asmVoidIn, rootedLv asmVoidIn⟩] := by simp [asmItems]
    rw [hl] at hok
    have := (hok _ (List.mem_singleton_self _)).2.1 ⟨rfl, _, _, rfl⟩
    exact Bool.false_ne_true this
  | asmUB _ _ _ hrm hpl => exact full_not_placed ⟨_, hrm, hpl⟩
  | asmVolUB _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrm hpl => exact full_not_placed ⟨_, hrm, hpl⟩
  | allocaUB _ hp _ _ _ => cases hp
  | atomicUB hp har => cases hp; cases har
  | atomicVolUB hp har => cases hp; cases har
  | atomicHitUB hp har => cases hp; cases har
  | atomicUBSome hp hu => cases hp; cases hu
  | exprUB hp hr => cases hp; cases hr
  | exprUBSome hp hr => cases hp; cases hr <;> (try cases ‹BFRedex _ _ _›) <;>
      simp [RedInSlice, NullptrRedex, accessed, vaAccessed] at *
  | exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  | callUB hp => cases hp
  | callPreUB hp | callPreCompUB hp => cases hp
  | stmtExprUB _ hp => cases hp
  | exprAggUB hp => cases hp
  | call _ hc => cases hc <;> (have hp := ‹Plug _ _ _ _›; cases hp)
  | condUB hc => rcases hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  | volUB hp hr => cases hp; cases hr
  | asmConflictUB hj => have := List.mem_of_getElem? hj; simp at this

/-- A revealed block filling `[1, 2 ^ 47 - 8)`, shared. -/
def bigSh : Block :=
  { size := Mem.addrBound - 9, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes (Mem.addrBound - 9)) }

/-- A shared eight-byte object at `2 ^ 47 - 8` holding a pointer to block
2, stored whole. -/
def ptrSh : Block :=
  { size := 8, align := 8, contents := fun i => .frag (.blk 2 0 .whole) i, alive := true, addr := some (Mem.addrBound - 8),
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dPtr }

/-- `bigSh`, `ptrSh`, and the one-byte object `ptrSh` points to (block 2),
not revealed and not shared. -/
def mSh : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some ptrSh else if b = 2 then some oneBlk
      else none, next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mSh_no_reveal : ¬ ∃ m' a, mSh.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [mSh] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mSh] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 bigSh 1 (by decide) rfl rfl trivial
    have e1 := hd 1 ptrSh (Mem.addrBound - 8) (by decide) rfl rfl trivial
    simp [bigSh, ptrSh, oneBlk, Mem.addrBound] at h1 e0 e1
    omega

/-- The object is reachable through the pointer stored whole in `ptrSh`. -/
theorem mSh_reach (roots : List Val) : mSh.Reachable roots 2 :=
  ⟨⟨oneBlk, rfl, rfl⟩, .inr (.inr ⟨1, ptrSh, 0, rfl, rfl, rfl, by decide, ⟨.blk 2 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩⟩)⟩

/-- So what the environment can reach cannot all be shared. -/
theorem mSh_no_closure (roots : List Val) : ¬ ∃ m₃, mSh.ExposeClosure roots m₃ := by
  rintro ⟨m₃, h⟩
  cases h with
  | done h => have := h 2 oneBlk (mSh_reach roots) rfl; simp [oneBlk] at this
  | step hs _ =>
    cases hs with
    | @mk b _ _ _ hb hsh hshare =>
      cases hshare with
      | mk hr _ =>
        rcases b with _ | _ | _ | b
        · simp [mSh] at hb; subst hb; simp [bigSh] at hsh
        · simp [mSh] at hb; subst hb; simp [ptrSh] at hsh
        · exact mSh_no_reveal ⟨_, _, hr⟩
        · simp [mSh] at hb

/-- With an address for every block (`Mem.withAddrs`), what the
environment can reach from `mSh` can be shared: the placement-free
shape of a return's sharing holds (#1132). -/
theorem mSh_fill_closure : ∃ m₃, (mSh.withAddrs fun _ => some 1).ExposeClosure [.int 0] m₃ := by
  refine ⟨_, .step (.mk (b := 2) (mSh_reach_fill) rfl rfl (.mk (.known rfl rfl rfl) rfl)) (.done ?_)⟩
  intro b blk hr hb
  rcases b with _ | _ | _ | b <;> simp [mSh, Mem.withAddrs, Mem.update, bigSh, ptrSh, oneBlk] at hb <;> subst hb <;> rfl
where
  mSh_reach_fill : (mSh.withAddrs fun _ => some 1).Reachable [.int 0] 2 :=
    ⟨⟨{ oneBlk with addr := some 1 }, rfl, rfl⟩,
      .inr (.inr ⟨1, ptrSh, 0, rfl, rfl, rfl, by decide, ⟨.blk 2 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩⟩)⟩

/-- **A return whose reachable objects cannot all be shared for want of a
placement is refused** (#1132; restriction 1 (b), formerly
`Step.retOutShareUB`'s witness): a synthetic return of the `int` 0 from
`mSh`, where block 2 has no address (`mSh_no_reveal`), is a placement
refusal (`Step.retOutRefused`), not undefined. -/
theorem ret_out_share_refused (E : EnvSpec) (log : List Event) :
    Step SemTests.L2 E log (.ret (.int 0) .stop SemTests.actA [] mSh) none .refused := by
  obtain ⟨m₃, hcl⟩ := mSh_fill_closure
  exact .retOutRefused (f := fun _ => some 1) (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
    (by simpa [Cont.scopes, Mem.freeAll] using hcl) fun ⟨m₁, r, m₃, _, hto, hcl, _⟩ => by
    cases hto with
    | val h =>
      cases h with
      | int _ => exact mSh_no_closure _ ⟨m₃, by simpa [Cont.scopes, Mem.freeAll] using hcl⟩

/-- Infinitely many live exposed blocks, none shared. -/
def mInf : Mem :=
  { blocks := fun _ => some { oneBlk with exposed := true }, next := 0, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- From some block on, every block is live, exposed and unshared. -/
def InfUnshared (m : Mem) : Prop :=
  ∃ N, ∀ b, N ≤ b → ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.exposed = true ∧ blk.shared = false

theorem InfUnshared.step {roots : List Val} {m m' : Mem} (hs : m.ExposeStep roots m') (h : InfUnshared m) :
    InfUnshared m' := by
  obtain ⟨N, hN⟩ := h
  cases hs with
  | @mk b₀ _ _ _ _ _ hS =>
    refine ⟨max N (b₀ + 1), fun (b : Nat) (hb : max N (b₀ + 1) ≤ b) => ?_⟩
    have hb' : N ≤ b ∧ b₀ + 1 ≤ b := Nat.max_le.mp hb
    have hne : b ≠ b₀ := fun h => by subst h; exact Nat.lt_irrefl _ hb'.2
    obtain ⟨blk, h1, h2⟩ := hN b hb'.1
    cases hS with
    | mk hR _ =>
      cases hR with
      | known => exact ⟨blk, by simp [hne, h1], h2⟩
      | fresh => exact ⟨blk, by simp [hne, h1], h2⟩

/-- No sharing closure of a memory with infinitely many live exposed
unshared blocks: each step shares one. -/
theorem InfUnshared.no_closure {roots : List Val} {m m' : Mem} (hc : m.ExposeClosure roots m')
    (h : InfUnshared m) : False := by
  induction hc with
  | done hd =>
    obtain ⟨N, hN⟩ := h
    obtain ⟨blk, h1, h2, h3, h4⟩ := hN N (Nat.le_refl N)
    have := hd N blk ⟨⟨blk, h1, h2⟩, .inl ⟨blk, h1, h3⟩⟩ h1
    rw [h4] at this; cases this
  | step hs _ ih => exact ih (h.step hs)

/-- **A return whose sharing closure fails at every choice of addresses
is undefined** (`Step.retOutShareUB`, #1132): returning the `int` 0
from `mInf`, which reaches infinitely many unshared blocks, converts,
but no choice of addresses lets the return share them all, so no
placement would help. -/
theorem ret_out_share_ub (E : EnvSpec) (log : List Event) :
    Step SemTests.L2 E log (.ret (.int 0) .stop SemTests.actA [] mInf) none .wrong :=
  .retOutShareUB (fun _ _ _ _ _ h => by cases h) rfl rfl ⟨fun _ => none, _, _, .val (.int rfl)⟩
    fun ⟨f, m₁, r, m₃, hto, hcl⟩ => by
      cases hto with
      | val h =>
        cases h with
        | int _ =>
          refine InfUnshared.no_closure hcl ⟨0, fun b _ => ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- **... and only refused** (#1132): from `mSh`, that return has no
other step, so it is not undefined (`Step.retOutShareUB` and
`Step.retOutUB` need the shape to fail, `Step.retOut` the sharing at
`mSh` itself). -/
theorem ret_out_share_only_refused {E : EnvSpec} {log : List Event} {l : Option Event} {s' : State}
    (h : Step SemTests.L2 E log (.ret (.int 0) .stop SemTests.actA [] mSh) l s') : l = none ∧ s' = .refused := by
  cases h with
  | retOutRefused => exact ⟨rfl, rfl⟩
  | retOut _ _ hto hcl =>
    cases hto with
    | val h =>
      cases h with
      | int _ => exact absurd ⟨_, by simpa [Cont.scopes, Mem.freeAll] using hcl⟩ (mSh_no_closure _)
  | retOutUB _ _ _ _ hno => exact absurd ⟨fun _ => none, _, _, .val (.int rfl)⟩ hno
  | retOutShareUB _ _ _ _ hno =>
    obtain ⟨m₃, hcl⟩ := mSh_fill_closure
    exact absurd ⟨fun _ => some 1, _, _, m₃, .val (.int rfl), by simpa [Cont.scopes, Mem.freeAll] using hcl⟩ hno
  | retNoreturnUB hn => exact absurd hn (by unfold Linked.NoreturnFn; decide)
  | retOutMem _ hd | retOutMemRefused _ hd | retOutMemShareUB _ hd | retOutMemGone _ hd => exact nomatch hd

/-- **A return whose sharing closure fails at every choice of addresses
is not refused** (#1132): the return of `ret_out_share_ub`, whose value
converts, has no placement-free shape (`Step.retOutRefused`'s sharing). -/
theorem ret_noshare_not_refused (E : EnvSpec) (log : List Event) :
    ¬ Step SemTests.L2 E log (.ret (.int 0) .stop SemTests.actA [] mInf) none .refused := by
  intro h
  cases h with
  | retOutRefused _ _ hto hcl =>
    cases hto with
    | val h =>
      cases h with
      | int _ => exact InfUnshared.no_closure hcl ⟨0, fun b _ => ⟨_, rfl, rfl, rfl, rfl⟩⟩
  | retOutMemRefused _ hd => exact nomatch hd

/-- **A return whose value converts at no choice of addresses is not
refused** (#1132): returning an indeterminate `int` from `mSh` has no
placement-free shape (`Mem.withAddrs`), so it is not a placement
refusal (`Step.retOutRefused`), whatever addresses are missing; it is
undefined (`Step.retOutUB`). -/
theorem ret_undef_not_refused (E : EnvSpec) (log : List Event) :
    ¬ Step SemTests.L2 E log (.ret .undef .stop SemTests.actA [] mSh) none .refused := by
  intro h
  cases h with
  | retOutRefused _ _ hto =>
    cases hto with
    | val h => cases h
  | retOutMemRefused _ hd => exact nomatch hd

/-- `ptrSh` with only its first byte a fragment of the pointer to block 2
(see `Mem.WordReach`). -/
def fragSh : Block := { ptrSh with contents := fun i => if i = 0 then .frag (.blk 2 0 .whole) 0 else .int 0 }

/-- `mSh` with `fragSh` in place of `ptrSh`. -/
def mFr : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragSh else if b = 2 then some oneBlk
      else none, next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mFr_no_reveal : ¬ ∃ m' a, mFr.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [mFr] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFr] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 bigSh 1 (by decide) rfl rfl trivial
    have e1 := hd 1 fragSh (Mem.addrBound - 8) (by decide) rfl rfl trivial
    simp [bigSh, fragSh, ptrSh, oneBlk, Mem.addrBound] at h1 e0 e1
    omega

/-- The fragment at `2 ^ 47 - 8` has no `ExposeFrags`. -/
theorem mFr_no_expose (i : Nat) : ¬ ∃ m₁, Mem.ExposeFrags mFr [.frag (.blk 2 0 .whole) i] m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | fragLive _ hp _ =>
    cases hp with
    | blk _ _ he => cases he with | mk hr _ => exact mFr_no_reveal ⟨_, _, hr⟩
  | fragDead hnl => exact hnl ⟨oneBlk, rfl, rfl⟩
  | other h => exact h _ _ rfl

theorem mFr_shared_at : Mem.SharedAt mFr (Mem.addrBound - 8) 1 fragSh (Mem.addrBound - 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [fragSh, ptrSh, Mem.addrBound]⟩

/-- The first byte of `n` is `n % 256`. -/
theorem byte0_toNat (n : Nat) : ((bytesOfInt 8 (n : Int)).getD 0 0).toNat = n % 256 := by
  simp [bytesOfInt]

/-- `Mem.ByteMayRead` holds of `mFr`'s fragment for every `v`. -/
theorem mFr_may_read (v : BitVec 8) : Mem.ByteMayRead mFr (.frag (.blk 2 0 .whole) 0) v := by
  have := v.isLt
  refine ⟨fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else 256 + v.toNat,
    fun b blk hb => ?_, fun c hc => by simp [mFr] at hc, fun b blk hb hp => ?_, ?_⟩
  · rcases b with _ | _ | _ | b <;> simp [mFr] at hb <;> subst hb <;>
      simp [bigSh, fragSh, ptrSh, oneBlk, Block.Fits, Mem.addrBound] <;> omega
  · rcases hp with ⟨_, hp⟩ | ⟨_, _, hp⟩ <;> simp [Mem.norm] at hp
    obtain ⟨rfl, -⟩ := hp; simp [mFr] at hb; subst hb; simp [oneBlk, Mem.addrBound]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.norm, Ptr.loc, locOf, Nat.add_zero]
    rw [byte0_toNat]
    simp only [show (2 : BlockId) ≠ 0 by decide, show (2 : BlockId) ≠ 1 by decide, ite_false]
    omega

/-- `mFr` with a second unrevealed block, 3, recorded at `2 ^ 48`: a
comparison on a block other than the fragment's. -/
def mFrU : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragSh else if b = 2 then some oneBlk
      else if b = 3 then some oneBlk else none, next := 4, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none,
    ambRep := id, vaLive := fun _ _ => false, constraints := [⟨.blk 3 0, .addr (BitVec.ofNat 64 (2 ^ 48)), true⟩] }

/-- See `Mem.ByteMayRead` (mutant `rf-bytemayread-own`). -/
theorem mFrU_may_read (v : BitVec 8) : Mem.ByteMayRead mFrU (.frag (.blk 2 0 .whole) 0) v := by
  have := v.isLt
  refine ⟨fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else if b = 2 then 256 + v.toNat
      else 2 ^ 48, fun b blk hb => ?_, fun c hc => ?_, fun b blk hb hp => ?_, ?_⟩
  · rcases b with _ | _ | _ | _ | b <;> simp [mFrU] at hb <;> subst hb <;>
      simp [bigSh, fragSh, ptrSh, oneBlk, Block.Fits, Mem.addrBound] <;> omega
  · simp [mFrU] at hc; subst hc; simp [locOf]
  · rcases hp with ⟨_, hp⟩ | ⟨_, _, hp⟩ <;> simp [Mem.norm] at hp
    obtain ⟨rfl, -⟩ := hp; simp [mFrU] at hb; subst hb; simp [oneBlk, Mem.addrBound]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.norm, Ptr.loc, locOf, Nat.add_zero]
    rw [byte0_toNat]
    simp only [show (2 : BlockId) ≠ 0 by decide, show (2 : BlockId) ≠ 1 by decide, ite_false, ite_true]
    omega

/-- `mFr` with a recorded comparison of block 2's start with `2 ^ 48 + 5`. -/
def mFrC : Mem := { mFr with constraints := [⟨.blk 2 0, .addr (BitVec.ofNat 64 (2 ^ 48 + 5)), true⟩] }

/-- See `Mem.ByteMayRead` and `mFrC_no_read`. -/
theorem mFrC_split :
    (∃ pl, Mem.Consistent mFrC pl ∧ (bytesOfInt 8 (locOf pl (mFrC.norm (.blk 2 0 .whole)).loc)).getD 0 0 = 5) ∧
    ∃ pl, (∀ b blk, mFrC.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧
      pl b + blk.size ≤ Mem.addrBound ∧ ∀ a, blk.addr = some a → pl b = a) ∧
      (bytesOfInt 8 (locOf pl (mFrC.norm (.blk 2 0 .whole)).loc)).getD 0 0 = 5 := by
  refine ⟨⟨fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else 2 ^ 48 + 5,
    ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩, ?_⟩,
    fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else 256 + 5, fun b blk hb => ?_, ?_⟩
  · rcases b with _ | _ | _ | b <;> simp [mFrC, mFr] at hb <;> subst hb <;>
      simp [bigSh, fragSh, ptrSh, oneBlk, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | b <;> rcases b' with _ | _ | _ | b' <;> simp [mFrC, mFr] at hb hb' hne <;>
      subst hb hb' <;> simp [bigSh, fragSh, ptrSh, oneBlk, Mem.addrBound]
  · simp [mFrC] at hc; subst hc; simp [locOf]
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.norm, Ptr.loc, locOf, Nat.add_zero]
    rw [byte0_toNat]; simp
  · rcases b with _ | _ | _ | b <;> simp [mFrC, mFr] at hb <;> subst hb <;>
      simp [bigSh, fragSh, ptrSh, oneBlk, Mem.addrBound]
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.norm, Ptr.loc, locOf, Nat.add_zero]
    rw [byte0_toNat]; simp

/-- **No `Mem.ByteMayRead` against `mFrC`'s comparison** (mutant
`rf-bytemayread-observed`; see `mFrC_split`). -/
theorem mFrC_no_read : ¬ Mem.ByteMayRead mFrC (.frag (.blk 2 0 .whole) 0) 5 := by
  rintro ⟨pl, -, hc, hown, -⟩
  have h := hc _ (List.mem_singleton_self _)
  have h2 := hown 2 oneBlk rfl (.inl ⟨0, _, rfl⟩)
  simp [locOf] at h
  simp [oneBlk, Mem.addrBound] at h2
  omega

/-- **Negative for `Mem.ByteMayRead`'s bound** (mutant
`rf-bytemayread-bound`). -/
theorem mFr_no_read_high : ¬ Mem.ByteMayRead mFr (.frag (.blk 2 0 .whole) 6) 1 := by
  rintro ⟨pl, -, -, hown, hv⟩
  have h2 := hown 2 oneBlk rfl (.inl ⟨0, _, rfl⟩)
  have hv' := congrArg BitVec.toNat hv
  simp only [Mem.norm, Ptr.loc, locOf, Nat.add_zero] at hv'
  simp [oneBlk, Mem.addrBound] at h2
  simp [bytesOfInt] at hv'
  omega

/-! ### `Mem.ByteMayRead`, pinned from both sides -/

/-- **Realisability**: the byte that a consistent placement with every
block below the bound gives for a fragment is one `Mem.ByteMayRead`
allows. -/
theorem byteMayRead_of_bounded {m : Mem} {pl : BlockId → Nat} (hc : Mem.Consistent m pl)
    (hb : Mem.Bounded m pl) : ∀ p (i : Nat),
    Mem.ByteMayRead m (.frag p i) ((bytesOfInt 8 (locOf pl (m.norm p).loc)).getD i 0) :=
  fun _ _ => ⟨pl, fun b blk h => hc.1 b blk h, hc.2.2, fun b blk h _ => hb b blk h, rfl⟩

/-- **Soundness** (see `Mem.ByteMayRead`). -/
theorem byteMayRead_sound {m : Mem} {p : Ptr} {i : Nat} {v : BitVec 8}
    (h : m.ByteMayRead (.frag p i) v) : ∃ pl : BlockId → Nat,
      (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧ blk.Fits ∧
        ∀ a, blk.addr = some a → pl b = a) ∧
      (∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) ∧
      (∀ b blk, m.blocks b = some blk →
        ((∃ off s, m.norm p = .blk b off s) ∨ ∃ b₁ j s, m.norm p = .amb b₁ b j s) → pl b + blk.size ≤ Mem.addrBound) ∧
      (bytesOfInt 8 (locOf pl (m.norm p).loc)).getD i 0 = v := h

/-- **Coverage** (see `Mem.ByteMayRead`, `Mem.EnvOps` and
`Mem.EnvPlaceFail`). -/
theorem read_frag_covered {A : Nat → Prop} {m : Mem} {a : Nat} {b : BlockId} {blk : Block} {base : Nat}
    {p : Ptr} {i : Nat} {v : BitVec 8}
    (hsa : m.SharedAt a b blk base) (hc : blk.contents (a - base) = .frag p i)
    (hin : m.FragsInBlock [.frag p i])
    (hv : (∃ m₁, m.ExposeFrags [.frag p i] m₁ ∧
        (m₁.intByte (.frag p i) = some v ∨ m₁.intByte (.frag p i) = none)) ∨
      ((¬ ∃ m₁, m.ExposeFrags [.frag p i] m₁) ∧ ∃ pl : BlockId → Nat,
        (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧ blk.Fits ∧
          ∀ a, blk.addr = some a → pl b = a) ∧
        (∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) ∧
        (∀ b blk, m.blocks b = some blk →
          ((∃ off s, m.norm p = .blk b off s) ∨ ∃ b₁ j s, m.norm p = .amb b₁ b j s) → pl b + blk.size ≤ Mem.addrBound) ∧
        (bytesOfInt 8 (locOf pl (m.norm p).loc)).getD i 0 = v)) :
    (∃ m', m.EnvOps A [.read a v] m') ∨ m.EnvPlaceFail A [.read a v] := by
  rcases hv with ⟨m₁, hex, hby⟩ | ⟨hno, hmay⟩
  · rw [← hc] at hex hby
    by_cases hcl : ∃ m', Mem.ExposeClosure [] m₁ m'
    · obtain ⟨m', hcl⟩ := hcl
      exact .inl ⟨m', .read ⟨b, blk, base, m₁, hsa, hex, hby, hcl⟩ .nil⟩
    · exact .inr (.readClosure hsa hex hby hcl)
  · have hm : m.ByteMayRead (.frag p i) v := hmay
    rw [← hc] at hin hm hno
    exact .inr (.readExpose hsa hin hm hno)

/-- See `Mem.ByteMayRead`. -/
abbrev FragPlaced (m : Mem) (p : Ptr) (i : Nat) (v : BitVec 8) : Prop :=
  ∃ pl : BlockId → Nat,
    (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧ blk.Fits ∧
      ∀ a, blk.addr = some a → pl b = a) ∧
    (∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) ∧
    (∀ b blk, m.blocks b = some blk →
      ((∃ off s, m.norm p = .blk b off s) ∨ ∃ b₁ j s, m.norm p = .amb b₁ b j s) → pl b + blk.size ≤ Mem.addrBound) ∧
    (bytesOfInt 8 (locOf pl (m.norm p).loc)).getD i 0 = v

/-- See `read_frag_classified`. -/
abbrev FragReadable (m : Mem) (p : Ptr) (i : Nat) (v : BitVec 8) : Prop :=
  (∃ m₁, m.ExposeFrags [.frag p i] m₁ ∧ (m₁.intByte (.frag p i) = some v ∨ m₁.intByte (.frag p i) = none)) ∨
    ((¬ ∃ m₁, m.ExposeFrags [.frag p i] m₁) ∧ FragPlaced m p i v)

/-- See `FragReadable` and `byteMayRead_of_bounded`. -/
theorem read_frag_classified {A : Nat → Prop} {m : Mem} {a : Nat} {b : BlockId} {blk : Block} {base : Nat}
    {p : Ptr} {i : Nat} (v : BitVec 8)
    (hsa : m.SharedAt a b blk base) (hc : blk.contents (a - base) = .frag p i)
    (hall : ∀ b' blk' base', m.SharedAt a b' blk' base' → blk'.contents (a - base') = .frag p i)
    (hin : m.FragsInBlock [.frag p i]) :
    ((∃ m', m.EnvOps A [.read a v] m') ∨ m.EnvPlaceFail A [.read a v]) ↔ FragReadable m p i v := by
  constructor
  · have hro : ∀ m', m.ReadOK a v m' → FragReadable m p i v := fun m' ⟨b', blk', base', m₁, hs', he, hby, _⟩ => by
      rw [hall _ _ _ hs'] at he hby; exact .inl ⟨m₁, he, hby⟩
    rintro (⟨m', h⟩ | h)
    · cases h with
      | read hr _ => exact hro _ hr
    · cases h with
      | readExpose hs' _ hm hno => rw [hall _ _ _ hs'] at hm hno; exact .inr ⟨hno, hm⟩
      | readClosure hs' he hby _ => rw [hall _ _ _ hs'] at he hby; exact .inl ⟨_, he, hby⟩
      | read hr _ => exact hro _ hr
  · exact read_frag_covered hsa hc hin

/-- A pending call of `g`, returning `int`. -/
def gFrame (c : ExprCont) (k : Cont) (a : Act) : Frame := .pending "g" [] [] SemTests.intTy (.hole []) c k a

/-- **`Step.envPlaceUB`'s witness through `readExpose`** (restriction
1 (b)): a step from a synthetic waiting state, a read of `fragSh`'s
fragment during a call of `g`. -/
theorem env_read_place_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    Step SemTests.L2 {} log (.wait [gFrame c k a] mFr) (some (.envStep [.read (Mem.addrBound - 8) v])) .wrong := by
  refine .envPlaceUB rfl trivial ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (.readExpose mFr_shared_at
    (fun p i hm _ => by
      simp only [fragSh, List.mem_singleton] at hm; cases hm; exact ⟨oneBlk, rfl, by decide⟩)
    (mFr_may_read v) fun ⟨m₁, he⟩ => ?_)
    (Mem.not_envOps_erase (by unmarked [mFr]) fun ⟨m', h⟩ => ?_)
  · exact mFr_no_expose _ ⟨m₁, by simpa [fragSh] using he⟩
  · cases h with
    | read hr _ =>
      obtain ⟨b, blk, base, m₁, hsa, he, -⟩ := hr
      obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := hsa
      rcases b with _ | _ | _ | b
      · simp [mFr] at hb; subst hb; simp [bigSh] at ha; subst ha; simp [bigSh, Mem.addrBound] at hlt
      · simp [mFr] at hb; subst hb; simp [fragSh, ptrSh] at ha; subst ha
        exact mFr_no_expose _ ⟨m₁, by simpa [fragSh] using he⟩
      · simp [mFr] at hb; subst hb; simp [oneBlk] at hsh
      · simp [mFr] at hb

/-- The failing read of `mFr` has no `EnvOps`. -/
theorem mFr_no_envOps (v : BitVec 8) :
    ¬ ∃ m', mFr.EnvOps ({} : EnvSpec).imageArea [.read (Mem.addrBound - 8) v] m' := by
  rintro ⟨m', h⟩
  cases h with
  | read hr _ =>
    obtain ⟨b, blk, base, m₁, hsa, he, -⟩ := hr
    obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := hsa
    rcases b with _ | _ | _ | b
    · simp [mFr] at hb; subst hb; simp [bigSh] at ha; subst ha; simp [bigSh, Mem.addrBound] at hlt
    · simp [mFr] at hb; subst hb; simp [fragSh, ptrSh] at ha; subst ha
      exact mFr_no_expose _ ⟨m₁, by simpa [fragSh] using he⟩
    · simp [mFr] at hb; subst hb; simp [oneBlk] at hsh
    · simp [mFr] at hb

/-- **`env_read_place_ub`'s read with no call pending is not `.wrong`**
(see `EnvRespOK`, which for an `envStep` asks for an external call at
the head of the stack, so the same holds with an `asm` block there; this test takes the
empty stack; mutant `rf-envresp-pending`). -/
theorem env_read_no_pending (log : List Event) (v : BitVec 8) :
    ¬ Step SemTests.L2 {} log (.wait [] mFr) (some (.envStep [.read (Mem.addrBound - 8) v])) .wrong := by
  intro h
  cases h with
  | envPlaceUB _ _ hr _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := hr; cases h

/-- No reading of 2 as a `_Bool`. -/
theorem ofAbi_not_bool2 {T cs es m t a m' v} (h : OfAbi T cs es m t a m' v)
    (ht : t = .int .bool) (ha : a = .mk 8 2) : False := by
  cases h with
  | int hk => cases ht; exact hk rfl
  | bool hv => cases ha; exact absurd hv (by decide)
  | _ => cases ht

/-- `_Bool`. -/
def boolQ : LeanCFrontend.Ast.QualType := .mk (.int .bool) {} none

/-- A pending call of `g`, returning `_Bool`. -/
def gBoolFrame (c : ExprCont) (k : Cont) (a : Act) : Frame := .pending "g" [] [] boolQ (.hole []) c k a

/-- **A return of 2 for a `_Bool` with `env_read_place_ub`'s read is not
`.wrong`** (see `EnvRespOK`; mutant `rf-envresp-decode`). -/
theorem env_ret_bad_bool_not_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    ¬ Step SemTests.L2 {} log (.wait [gBoolFrame c k a] mFr)
      (some (.extRet (some (.mk 8 2)) [.read (Mem.addrBound - 8) v])) .wrong := by
  intro h
  cases h with
  | envPlaceUB _ _ hr _ _ =>
    obtain ⟨-, _, _, _, _, _, _, _, _, _, hs, m₂, w, hd⟩ := hr
    cases hs
    cases hd with
    | val h => exact ofAbi_not_bool2 h rfl rfl
  | extRetNoreturnUB _ hops => exact mFr_no_envOps v ⟨_, Proof.CStep.envOps_noAlloc hops (by simp)⟩

/-- **`Step.envPlaceUB`'s witness for a return**: `g` returns the
`_Bool` 1 with `env_read_place_ub`'s read. -/
theorem env_ret_place_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    Step SemTests.L2 {} log (.wait [gBoolFrame c k a] mFr)
      (some (.extRet (some (.mk 8 1)) [.read (Mem.addrBound - 8) v])) .wrong :=
  .envPlaceUB rfl trivial ⟨rfl, _, _, _, _, _, _, _, _, _, rfl, _, _, .val (.bool (by decide))⟩
    (.readExpose mFr_shared_at
      (fun p i hm _ => by
        simp only [fragSh, List.mem_singleton] at hm; cases hm; exact ⟨oneBlk, rfl, by decide⟩)
      (mFr_may_read v) fun ⟨m₁, he⟩ => mFr_no_expose _ ⟨m₁, by simpa [fragSh] using he⟩)
    (Mem.not_envOps_erase (by unmarked [mFr]) fun ⟨m₁, h⟩ => mFr_no_envOps v ⟨m₁, Proof.CStep.envOps_noAlloc h (by simp)⟩)

/-! ### A read whose closure has no address left (`EnvPlaceFail.readClosure`)

Fixture `mRc` (see its blocks). -/

def rcL : Block :=
  { size := 7, align := 1, contents := fun _ => .undef, alive := true, addr := some 1, exposed := true,
    born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes 7) }

def rcH : Block :=
  { size := Mem.addrBound - 16, align := 1, contents := fun i => if i = 0 then .frag (.blk 2 0 .whole) 0 else .int 0,
    alive := true, addr := some 16, exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes (Mem.addrBound - 16)) }

def rcX : Block :=
  { size := 8, align := 8, contents := fun i => .frag (.blk 3 0 .whole) i, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dPtr }

def rcY : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dLong }

def mRc : Mem :=
  { blocks := fun b => if b = 0 then some rcL else if b = 1 then some rcH else if b = 2 then some rcX
      else if b = 3 then some rcY else none,
    next := 4, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `x` and `y` both need `[8, 16)`: no bounded placement. -/
theorem rc_unbounded : ¬ ∃ pl, Mem.Consistent mRc pl ∧ Mem.Bounded mRc pl := by
  rintro ⟨pl, hc, hbd⟩
  have p0 := (hc.1 0 _ rfl).2.2.2 1 rfl
  have p1 := (hc.1 1 _ rfl).2.2.2 16 rfl
  have q2 := (hc.1 2 _ rfl).2.1
  have q3 := (hc.1 3 _ rfl).2.1
  have d20 := hc.2.1 2 0 _ _ (by decide) rfl rfl trivial trivial
  have d21 := hc.2.1 2 1 _ _ (by decide) rfl rfl trivial trivial
  have d30 := hc.2.1 3 0 _ _ (by decide) rfl rfl trivial trivial
  have d31 := hc.2.1 3 1 _ _ (by decide) rfl rfl trivial trivial
  have d23 := hc.2.1 2 3 _ _ (by decide) rfl rfl trivial trivial
  have b2 := hbd 2 _ rfl
  have b3 := hbd 3 _ rfl
  simp only [rcL, rcH, rcX, rcY, Mem.addrBound] at p0 p1 q2 q3 d20 d21 d30 d31 d23 b2 b3
  omega

/-- `x` at 8, `y` at `Mem.addrBound`. -/
def plRc (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 16 else if b = 2 then 8 else Mem.addrBound

theorem rc_valid8 : mRc.ValidAddr 2 rcX 8 := by
  refine ⟨by decide, by decide, by simp [rcX, Mem.addrBound], fun b' blk' a' hne hb' ha' _ => ?_, plRc,
    ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mRc] at hc⟩,
      fun h => absurd h rc_unbounded⟩, rfl⟩
  · rcases b' with _ | _ | _ | _ | b' <;> simp [mRc] at hb' hne <;> subst hb' <;>
      simp [rcL, rcH, rcY] at ha' <;> subst ha' <;> simp [rcX, rcL, rcH, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | b <;> simp [mRc] at hb <;> subst hb <;>
      simp [plRc, rcL, rcH, rcX, rcY, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
      simp [mRc] at hb hb' hne <;> subst hb hb' <;> simp [plRc, rcL, rcH, rcX, rcY, Mem.addrBound]

/-- The blocks of `mRc`, with `x` revealed at 8 and exposed, shared or not. -/
def RcBad (m : Mem) : Prop :=
  m.blocks 0 = some rcL ∧ m.blocks 1 = some rcH ∧
    (∃ s, m.blocks 2 = some { rcX with addr := some 8, exposed := true, shared := s }) ∧
    m.blocks 3 = some rcY ∧ ∀ b : Nat, 4 ≤ b → m.blocks b = none

theorem rcBad_no_reveal {m : Mem} (h : RcBad m) : ¬ ∃ m' a, m.Reveal 3 m' a := by
  rintro ⟨m', a, hr⟩
  obtain ⟨h0, h1, ⟨s, h2⟩, h3, -⟩ := h
  cases hr with
  | known hb _ ha => rw [h3] at hb; cases hb; cases ha
  | fresh hb _ _ hv =>
    rw [h3] at hb; cases hb
    obtain ⟨hal, h0', h1', hd, -⟩ := hv
    have e0 := hd 0 _ 1 (by decide) h0 rfl trivial
    have e1 := hd 1 _ 16 (by decide) h1 rfl trivial
    have e2 := hd 2 _ 8 (by decide) h2 rfl trivial
    simp only [rcL, rcH, rcX, rcY, Mem.addrBound] at hal h1' e0 e1 e2
    omega

theorem rcBad_step {m m₁ : Mem} (h : RcBad m) (hs : Mem.ExposeStep [] m m₁) : RcBad m₁ := by
  obtain ⟨h0, h1, ⟨s, h2⟩, h3, h4⟩ := h
  cases hs with
  | @mk b blk a hr hb hsh hshare =>
    rcases b with _ | _ | _ | _ | b
    · rw [h0] at hb; cases hb; simp [rcL] at hsh
    · rw [h1] at hb; cases hb; simp [rcH] at hsh
    · rw [h2] at hb; cases hb
      cases hshare with
      | mk hrv hb' =>
        cases hrv with
        | known hb'' _ _ =>
          rw [h2] at hb'; cases hb'
          refine ⟨by simp [Mem.update, h0], by simp [Mem.update, h1], ⟨true, by simp [Mem.update]⟩,
            by simp [Mem.update, h3], fun b hb => ?_⟩
          simp [Mem.update, show b ≠ 2 by omega, h4 b hb]
        | fresh hb'' _ hna _ => rw [h2] at hb''; cases hb''; cases hna
    · cases hshare with | mk hrv _ => exact absurd ⟨_, _, hrv⟩ (rcBad_no_reveal ⟨h0, h1, ⟨s, h2⟩, h3, h4⟩)
    · rw [h4 (b + 1 + 1 + 1 + 1) (by omega)] at hb; cases hb

/-- No `ExposeClosure []` from an `RcBad` memory. -/
theorem rcBad_no_closure {m m₃ : Mem} (h : RcBad m) (hc : m.ExposeClosure [] m₃) : False := by
  revert h
  induction hc with
  | done hd =>
    intro h
    obtain ⟨-, -, ⟨s, h2⟩, h3, -⟩ := h
    cases s
    · have := hd 2 _ ⟨⟨_, h2, rfl⟩, .inl ⟨_, h2, rfl⟩⟩ h2
      cases this
    · have := hd 3 _ ⟨⟨_, h3, rfl⟩, .inr (.inr ⟨2, _, 0, h2, rfl, rfl, by decide,
        ⟨.blk 3 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩⟩)⟩ h3
      simp [rcY] at this
  | step hs _ ih => intro h; exact ih (rcBad_step h hs)

/-- `mRc` with `x` revealed at 8 and exposed. -/
def mRcX : Mem :=
  (mRc.update 2 { rcX with addr := some 8 }).update 2 { rcX with addr := some 8, exposed := true }

theorem rc_expose_ok : Mem.ExposeFrags mRc [.frag (.blk 2 0 .whole) 0] mRcX :=
  .fragLive ⟨rcX, rfl, rfl⟩
    (.blk rfl (by decide) (.mk (blk := { rcX with addr := some 8 }) (.fresh rfl rfl rfl rc_valid8) (by simp [Mem.update])))
    .nil

theorem rcBad_mRcX : RcBad mRcX :=
  ⟨rfl, rfl, ⟨false, rfl⟩, rfl, fun b hb => by
    simp [mRcX, Mem.update, mRc, show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
      show b ≠ 3 by omega]⟩

/-- Every `ExposeFrags` of the fragment at 16 ends in an `RcBad` memory. -/
theorem rc_expose {m₁ : Mem} (h : Mem.ExposeFrags mRc [.frag (.blk 2 0 .whole) 0] m₁) : RcBad m₁ := by
  cases h with
  | fragLive _ hp hrest =>
    simp only [Mem.norm] at hp
    cases hp with
    | @blk _ _ _ _ a _ hb _ he =>
      simp [mRc] at hb; subst hb
      cases he with
      | mk hr hb' =>
        cases hr with
        | known hb _ ha => simp [mRc] at hb; subst hb; cases ha
        | fresh hb _ _ hv =>
          simp [mRc] at hb; subst hb
          obtain ⟨hal, h0, h1, hd, -⟩ := hv
          have e0 := hd 0 rcL 1 (by decide) rfl rfl trivial
          have e1 := hd 1 rcH 16 (by decide) rfl rfl trivial
          simp only [rcL, rcH, rcX, Mem.addrBound] at hal h1 e0 e1
          have ha : a = 8 := by omega
          subst ha
          simp [Mem.update] at hb'; subst hb'
          cases hrest
          exact ⟨by simp [Mem.update, mRc], by simp [Mem.update, mRc], ⟨false, by simp [Mem.update, rcX]⟩,
            by simp [Mem.update, mRc], fun b hb => by
              simp [Mem.update, mRc, show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
                show b ≠ 3 by omega]⟩
  | fragDead hnl => exact absurd ⟨rcX, rfl, rfl⟩ hnl
  | other h => exact absurd rfl (h _ _)

/-- The only shared byte at 16 is `rcH`'s first. -/
theorem rc_sharedAt {b : BlockId} {blk : Block} {base : Nat} (h : Mem.SharedAt mRc 16 b blk base) :
    b = 1 ∧ blk = rcH ∧ base = 16 := by
  obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := h
  rcases b with _ | _ | _ | _ | b
  · simp [mRc] at hb; subst hb; simp [rcL] at ha; subst ha; simp [rcL] at hlt
  · simp [mRc] at hb; subst hb; simp [rcH] at ha; exact ⟨rfl, rfl, ha.symm⟩
  · simp [mRc] at hb; subst hb; simp [rcX] at hsh
  · simp [mRc] at hb; subst hb; simp [rcY] at hsh
  · simp [mRc] at hb

/-- The byte the fragment reads as, once `x` is at 8. -/
theorem rc_byte {m : Mem} (h : RcBad m) : m.intByte (.frag (.blk 2 0 .whole) 0) = some 8 := by
  obtain ⟨-, -, ⟨s, h2⟩, -, -⟩ := h
  simp [Mem.intByte, Mem.ptrAddr, Mem.fragAddr, Mem.norm, h2, rcX]
  decide

/-- **`Step.envPlaceUB`'s witness through `readClosure`**: a read of 8
at 16 in `mRc`. -/
theorem env_read_closure_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) :
    Step SemTests.L2 {} log (.wait [gFrame c k a] mRc) (some (.envStep [.read 16 8])) .wrong := by
  refine .envPlaceUB rfl trivial ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    (.readClosure (b := 1) (blk := rcH) (base := 16) ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by
      simp [rcH, Mem.addrBound]⟩ rc_expose_ok (.inl (rc_byte rcBad_mRcX))
      fun ⟨m', h⟩ => rcBad_no_closure rcBad_mRcX h) (Mem.not_envOps_erase (by unmarked [mRc]) fun ⟨m', h⟩ => ?_)
  cases h with
  | read hr _ =>
    obtain ⟨b, blk, base, m₁, hsa, he, -, hcl⟩ := hr
    obtain ⟨rfl, rfl, rfl⟩ := rc_sharedAt hsa
    exact rcBad_no_closure (rc_expose he) hcl

/-- **In `mRc`, a read at 16 reporting any byte but 8 is not `.wrong`**
(see `EnvPlaceFail.readClosure`; mutant `rf-envplace-closure-byte`). -/
theorem env_read_closure_wrong_byte (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8)
    (hv : v ≠ 8) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mRc) (some (.envStep [.read 16 v])) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ hf _ =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf with
    | readExpose hsa _ _ hne =>
      obtain ⟨rfl, rfl, rfl⟩ := rc_sharedAt hsa
      exact hne ⟨_, rc_expose_ok⟩
    | readClosure hsa hex hb _ =>
      obtain ⟨rfl, rfl, rfl⟩ := rc_sharedAt hsa
      have h8 := rc_byte (rc_expose hex)
      rcases hb with hb | hb <;> rw [show rcH.contents (16 - 16) = .frag (.blk 2 0 .whole) 0 from rfl, h8] at hb
      · exact hv (Option.some.inj hb).symm
      · cases hb
    | read _ hr => cases hr

/-- `fragSh` with its fragment two bytes into block 2, beyond the end of
that one-byte object. -/
def fragOob : Block := { ptrSh with contents := fun i => if i = 0 then .frag (.blk 2 2 .whole) 0 else .int 0 }

def mOob : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragOob else if b = 2 then some oneBlk
      else none, next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The fragment of `fragOob` has no `ExposeFrags` (see `PtrToInt`). -/
theorem mOob_no_expose : ¬ ∃ m₁, mOob.ExposeFrags [.frag (.blk 2 2 .whole) 0] m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | fragLive _ hp _ =>
    cases hp with
    | blk hb hle _ => simp [mOob] at hb; subst hb; simp [oneBlk] at hle
  | fragDead hnl => exact hnl ⟨oneBlk, rfl, rfl⟩
  | other h => exact h _ _ rfl

/-- The byte `mOob` shares at `2 ^ 47 - 8`. -/
theorem oob_sharedAt {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt mOob (Mem.addrBound - 8) b blk base) : blk.contents (Mem.addrBound - 8 - base) = .frag (.blk 2 2 .whole) 0 := by
  obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := h
  rcases b with _ | _ | _ | b
  · simp [mOob] at hb; subst hb; simp [bigSh] at ha; subst ha; simp [bigSh, Mem.addrBound] at hlt
  · simp [mOob] at hb; subst hb; simp [fragOob, ptrSh] at ha; subst ha; simp [fragOob]
  · simp [mOob] at hb; subst hb; simp [oneBlk] at hsh
  · simp [mOob] at hb

/-- **A read of `fragOob`'s fragment is not `.wrong`** (see
`EnvPlaceFail.readExpose`; mutant `rf-envplace-inblock`). -/
theorem env_read_oob_not_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mOob) (some (.envStep [.read (Mem.addrBound - 8) v])) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ hf _ =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf with
    | readExpose hsa hfr _ _ =>
      rw [oob_sharedAt hsa] at hfr
      obtain ⟨blk, hb, hle⟩ := hfr (.blk 2 2 .whole) 0 (List.mem_singleton_self _) ⟨oneBlk, rfl, rfl⟩
      simp [mOob] at hb; subst hb; simp [oneBlk] at hle
    | readClosure hsa hex _ _ => rw [oob_sharedAt hsa] at hex; exact mOob_no_expose ⟨_, hex⟩
    | read hr _ =>
      obtain ⟨b, blk, base, m₁, hsa, hex, -⟩ := hr
      rw [oob_sharedAt hsa] at hex; exact mOob_no_expose ⟨_, hex⟩

/-- `oneBlk` grown to eight bytes aligned to 8, a `long`. -/
def alBlk : Block := { oneBlk with size := 8, align := 8, ty := LDeep.declTy 0 dLong }

/-- `mFr` with `alBlk` as block 2. -/
def mFr8 : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragSh else if b = 2 then some alBlk
      else none, next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The byte `mFr8` shares at `2 ^ 47 - 8`. -/
theorem fr8_sharedAt {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt mFr8 (Mem.addrBound - 8) b blk base) : blk.contents (Mem.addrBound - 8 - base) = .frag (.blk 2 0 .whole) 0 := by
  obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := h
  rcases b with _ | _ | _ | b
  · simp [mFr8] at hb; subst hb; simp [bigSh] at ha; subst ha; simp [bigSh, Mem.addrBound] at hlt
  · simp [mFr8] at hb; subst hb; simp [fragSh, ptrSh] at ha; subst ha; simp [fragSh]
  · simp [mFr8] at hb; subst hb; simp [alBlk, oneBlk] at hsh
  · simp [mFr8] at hb

theorem mFr8_no_expose : ¬ ∃ m₁, mFr8.ExposeFrags [.frag (.blk 2 0 .whole) 0] m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | fragLive _ hp _ =>
    cases hp with
    | blk _ _ he =>
      cases he with
      | mk hr _ =>
        cases hr with
        | known hb _ ha => simp [mFr8] at hb; subst hb; cases ha
        | fresh hb _ _ hv =>
          simp [mFr8] at hb; subst hb
          obtain ⟨-, h0, h1, hd, -⟩ := hv
          have e0 := hd 0 bigSh 1 (by decide) rfl rfl trivial
          have e1 := hd 1 fragSh (Mem.addrBound - 8) (by decide) rfl rfl trivial
          simp [bigSh, fragSh, ptrSh, alBlk, oneBlk, Mem.addrBound] at h1 e0 e1
          omega
  | fragDead hnl => exact hnl ⟨alBlk, rfl, rfl⟩
  | other h => exact h _ _ rfl

/-- **In `mFr8`, a read of 1 at `2 ^ 47 - 8` is not `.wrong`** (see
`EnvPlaceFail.readExpose`; mutant `rf-envplace-expose-byte`). -/
theorem env_read_expose_wrong_byte (log : List Event) (c : ExprCont) (k : Cont) (a : Act) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mFr8) (some (.envStep [.read (Mem.addrBound - 8) 1])) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ hf _ =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf with
    | readExpose hsa _ hmay _ =>
      rw [fr8_sharedAt hsa] at hmay
      obtain ⟨pl, hpl, -, -, hv⟩ := hmay
      have h2 := (hpl 2 alBlk rfl).1
      have hv' := congrArg BitVec.toNat hv
      simp only [Mem.norm, Ptr.loc, locOf, Nat.add_zero] at hv'
      rw [byte0_toNat] at hv'
      simp [alBlk] at h2 hv'
      omega
    | readClosure hsa hex _ _ => rw [fr8_sharedAt hsa] at hex; exact mFr8_no_expose ⟨_, hex⟩
    | read hr _ =>
      obtain ⟨b, blk, base, m₁, hsa, hex, -⟩ := hr
      rw [fr8_sharedAt hsa] at hex; exact mFr8_no_expose ⟨_, hex⟩

/-- A shared byte holding the integer 7, at 1. -/
def intSh : Block :=
  { size := 1, align := 1, contents := fun _ => .int 7, alive := true, addr := some 1, exposed := true,
    born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dChar }

def mInt : Mem :=
  { blocks := fun b => if b = 0 then some intSh else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none,
    ambRep := id, vaLive := fun _ _ => false }

/-- **This `envStep` read of `mInt` is not `.wrong`** (see
`Step.envPlaceUB`). -/
theorem env_read_no_place_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mInt) (some (.envStep [.read 1 7])) .wrong := by
  intro h
  have hok : ∃ m₁, mInt.EnvOps (({} : EnvSpec).area log) [.read 1 7] m₁ :=
    ⟨_, .read ⟨0, intSh, 1, mInt, ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, .other (fun _ _ h => by cases h) .nil,
      .inl rfl, .done fun b blk _ hb => by
        rcases b with _ | b
        · simp [mInt] at hb; subst hb; rfl
        · simp [mInt] at hb⟩ .nil⟩
  cases h with
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn (Mem.envOps_eraseEnvMarks' hok)

/-! ### A return that one conversion completes (`Step.retOutShareUB`)

Fixture `mCh` (see its blocks). -/

def chL : Block :=
  { size := 7, align := 1, contents := fun _ => .undef, alive := true, addr := some 1, exposed := true,
    born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes 7) }

def chH : Block :=
  { size := Mem.addrBound - 24, align := 1, contents := fun _ => .undef, alive := true, addr := some 24,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes (Mem.addrBound - 24)) }

def chX : Block :=
  { size := 8, align := 1, contents := fun i => .frag (.blk 3 0 .whole) i, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := LDeep.declTy 0 (dBytes 8) }

def chY : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dLong }

def chZ : Block :=
  { size := 16, align := 16, contents := fun _ => .undef, alive := false, addr := none, exposed := false,
    born := 0, died := some 1, kind := .object true, owner := .unit, ty := LDeep.declTy 0 dLdbl }

def mCh : Mem :=
  { blocks := fun b => if b = 0 then some chL else if b = 1 then some chH else if b = 2 then some chX
      else if b = 3 then some chY else if b = 4 then some chZ else none,
    next := 5, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The value returned: `&x`. -/
def vCh : Val := .ptr (.blk 2 0 .whole)

/-- An activation of a function returning `int *`. -/
def actP : Act :=
  { SemTests.actA with fn := { SemTests.actA.fn with type := .mk (.mk (.pointer SemTests.intTy) {} none) [] false true } }

/-- Block 4 has no room below the bound, in any memory with it and the
high block. -/
theorem ch_unbounded {m : Mem} (h1 : m.blocks 1 = some chH) (h4 : m.blocks 4 = some chZ) :
    ¬ ∃ pl, Mem.Consistent m pl ∧ Mem.Bounded m pl := by
  rintro ⟨pl, hc, hbd⟩
  have p1 := (hc.1 1 _ h1).2.2.2 24 rfl
  have a4 := (hc.1 4 _ h4).1
  have q4 := (hc.1 4 _ h4).2.1
  have d := hc.2.1 1 4 _ _ (by decide) h1 h4 (by simp [Mem.lifetimesOverlap, chH, chZ]) trivial
  have b4 := hbd 4 _ h4
  simp only [chH, chZ, Mem.addrBound] at p1 a4 q4 d b4
  omega

/-- The placement with `x` at 8 and `y` at 16. -/
def plCh (b : BlockId) : Nat :=
  if b = 0 then 1 else if b = 1 then 24 else if b = 2 then 8 else if b = 3 then 16 else Mem.addrBound

/-- The placement with `x` at 12, `y` at `Mem.addrBound` and block 4 above it. -/
def plBad (b : BlockId) : Nat :=
  if b = 0 then 1 else if b = 1 then 24 else if b = 2 then 12 else if b = 3 then Mem.addrBound
    else Mem.addrBound + 16

/-- `mCh` once `x` is revealed at 12, whether exposed or shared yet. -/
def ChBad (m : Mem) : Prop :=
  m.blocks 0 = some chL ∧ m.blocks 1 = some chH ∧
    (∃ e s, m.blocks 2 = some { chX with addr := some 12, exposed := e, shared := s }) ∧
    m.blocks 3 = some chY ∧ m.blocks 4 = some chZ ∧ ∀ b : Nat, 5 ≤ b → m.blocks b = none

theorem chBad_no_reveal {m : Mem} (h : ChBad m) : ¬ ∃ m' a, m.Reveal 3 m' a := by
  rintro ⟨m', a, hr⟩
  obtain ⟨h0, h1, ⟨e, s, h2⟩, h3, -, -⟩ := h
  cases hr with
  | known hb _ ha => rw [h3] at hb; cases hb; cases ha
  | fresh hb _ _ hv =>
    rw [h3] at hb; cases hb
    obtain ⟨hal, -, h1', hd, -⟩ := hv
    have e0 := hd 0 _ 1 (by decide) h0 rfl trivial
    have e1 := hd 1 _ 24 (by decide) h1 rfl trivial
    have e2 := hd 2 _ 12 (by decide) h2 rfl trivial
    simp only [chL, chH, chX, chY, Mem.addrBound] at hal h1' e0 e1 e2
    omega

theorem chBad_step {m m₁ : Mem} (h : ChBad m) (hs : Mem.ExposeStep [vCh] m m₁) : ChBad m₁ := by
  obtain ⟨h0, h1, ⟨e, s, h2⟩, h3, h4, h5⟩ := h
  cases hs with
  | @mk b blk a hr hb hsh hshare =>
    rcases b with _ | _ | _ | _ | _ | b
    · rw [h0] at hb; cases hb; simp [chL] at hsh
    · rw [h1] at hb; cases hb; simp [chH] at hsh
    · rw [h2] at hb; cases hb
      cases hshare with
      | mk hrv hb' =>
        cases hrv with
        | known hb'' _ _ =>
          rw [h2] at hb'; cases hb'
          refine ⟨by simp [Mem.update, h0], by simp [Mem.update, h1], ⟨true, true, by simp [Mem.update]⟩,
            by simp [Mem.update, h3], by simp [Mem.update, h4], fun b hb => ?_⟩
          simp [Mem.update, show b ≠ 2 by omega, h5 b hb]
        | fresh hb'' _ hna _ => rw [h2] at hb''; cases hb''; cases hna
    · cases hshare with | mk hrv _ => exact absurd ⟨_, _, hrv⟩ (chBad_no_reveal ⟨h0, h1, ⟨e, s, h2⟩, h3, h4, h5⟩)
    · obtain ⟨blk', hb', hal⟩ := hr.1
      rw [h4] at hb'; cases hb'; simp [chZ] at hal
    · rw [h5 (b + 1 + 1 + 1 + 1 + 1) (by omega)] at hb; cases hb

/-- No `ExposeClosure` of `&x` from a `ChBad` memory. -/
theorem chBad_no_closure {m m₃ : Mem} (h : ChBad m) (hc : m.ExposeClosure [vCh] m₃) : False := by
  revert h
  induction hc with
  | done hd =>
    intro h
    obtain ⟨-, -, ⟨e, s, h2⟩, h3, -, -⟩ := h
    cases s
    · have := hd 2 _ ⟨⟨_, h2, rfl⟩, .inr (.inl ⟨vCh, List.mem_singleton_self _, .inl ⟨0, _, rfl⟩⟩)⟩ h2
      cases this
    · cases e <;>
      · have := hd 3 _ ⟨⟨_, h3, rfl⟩, .inr (.inr ⟨2, _, 0, h2, rfl, rfl, by decide,
          ⟨.blk 3 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩⟩)⟩ h3
        simp [chY] at this
  | step hs _ ih => intro h; exact ih (chBad_step h hs)

/-- `mCh` with `x` revealed at `a` and exposed: what converting `&x`
leaves. -/
def chExposed (a : Nat) : Mem :=
  (mCh.update 2 { chX with addr := some a }).update 2 { chX with addr := some a, exposed := true }

theorem ch_toAbi (a : Nat) (hv : mCh.ValidAddr 2 chX a) :
    ToAbiRet SemTests.L2 (SemTests.L2.comps actP.unit) (SemTests.L2.enums actP.unit) mCh
      actP.fn.type.ret.ty.nonAtomic vCh (chExposed a) (some (.mk 64 (BitVec.ofNat 64 (a + 0)))) :=
  .val (.ptr ⟨chX, rfl, rfl⟩ (.blk rfl (by decide) (.mk (blk := { chX with addr := some a }) (.fresh rfl rfl rfl hv) (by simp [Mem.update]))))

/-- **Returning `&x` from `mCh` is not `.wrong`, and is a step** (see
`Step.retOutShareUB`; mutant `rf-retoutshare-demonic`). -/
theorem ret_choice_not_ub (E : EnvSpec) (log : List Event) :
    (∃ m₁ r, ToAbiRet SemTests.L2 (SemTests.L2.comps actP.unit) (SemTests.L2.enums actP.unit) mCh
        actP.fn.type.ret.ty.nonAtomic vCh m₁ r ∧ ¬ ∃ m₃, (m₁.freeAll Cont.stop.scopes).ExposeClosure [vCh] m₃) ∧
      ¬ Step SemTests.L2 E log (.ret vCh .stop actP [] mCh) none .wrong ∧
      ∃ r sn s, Step SemTests.L2 E log (.ret vCh .stop actP [] mCh) (some (.retOut r sn)) s := by
  have hP : ∀ {m : Mem} {pl}, m.blocks 1 = some chH → m.blocks 4 = some chZ → Mem.Consistent m pl →
      Mem.Placement m pl := fun h1 h4 hc => ⟨hc, fun h => absurd h (ch_unbounded h1 h4)⟩
  have hv : ∀ a, (a = 8 ∨ a = 12) → mCh.ValidAddr 2 chX a := by
    rintro a ha
    refine ⟨Nat.mod_one a, by omega, by simp [chX, Mem.addrBound]; omega, fun b' blk' a' hne hb' ha' _ => ?_,
      if a = 8 then plCh else plBad, hP rfl rfl ?_, by rcases ha with rfl | rfl <;> rfl⟩
    · rcases b' with _ | _ | _ | _ | _ | b' <;> simp [mCh] at hb' hne <;> subst hb' <;>
        simp [chL, chH, chY, chZ] at ha' <;> subst ha' <;> simp [chX, chL, chH, Mem.addrBound] <;> omega
    · rcases ha with rfl | rfl
      · show Mem.Consistent mCh plCh; ch_cases
      · show Mem.Consistent mCh plBad; ch_cases
  have hr8 := ch_toAbi 8 (hv 8 (.inl rfl))
  -- The closure after `x` went to 8: share `x`, then `y` at 16.
  -- Its result's one shared fragment points to `y`, which has its address 16.
  have hcl : ∃ m₃, (chExposed 8).ExposeClosure [vCh] m₃ ∧ m₃.SharedResolved := by
    refine ⟨_, .step (.mk (b := 2) ⟨⟨_, rfl, rfl⟩, .inr (.inl ⟨vCh, List.mem_singleton_self _, .inl ⟨0, _, rfl⟩⟩)⟩ rfl rfl
      (.mk (.known rfl rfl rfl) rfl)) (.step (.mk (b := 3) (blk := chY) ?_ rfl rfl
      (.mk (blk := { chY with addr := some 16 }) (.fresh (blk := chY) (a := 16) rfl rfl rfl ?_) rfl)) (.done ?_)), ?_⟩
    · exact ⟨⟨_, rfl, rfl⟩, .inr (.inr ⟨2, _, 0, rfl, rfl, rfl, by decide, ⟨.blk 3 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩⟩)⟩
    · refine ⟨by decide, by decide, by simp [chY, Mem.addrBound], fun b' blk' a' hne hb' ha' _ => ?_,
        plCh, hP (by simp [chExposed, Mem.update, mCh]) (by simp [chExposed, Mem.update, mCh]) ?_, rfl⟩
      · rcases b' with _ | _ | _ | _ | _ | b' <;> simp [chExposed, Mem.update, mCh] at hb' hne <;> subst hb' <;>
          simp [chL, chH, chZ] at ha' <;> subst ha' <;> simp [chX, chY, chL, chH, Mem.addrBound]
      · unfold chExposed; ch_cases
    · intro b blk hrb hb
      rcases b with _ | _ | _ | _ | _ | b <;> simp [chExposed, Mem.update, mCh] at hb <;> subst hb
      all_goals first
        | rfl
        | (obtain ⟨blk', hb', hal⟩ := hrb.1
           simp [chExposed, Mem.update, mCh] at hb'; subst hb'; simp [chZ] at hal)
    · rintro p ⟨a, b, blk, base, i, ⟨hb, hal, -⟩, hc⟩ b' off _ blk' hn hb'
      rcases b with _ | _ | _ | _ | _ | b <;> simp [chExposed, Mem.update, mCh] at hb <;> subst hb <;>
        simp [chL, chH, chX, chY, chZ] at hc hal
      obtain ⟨rfl, -⟩ := hc
      dsimp only [Mem.norm] at hn
      cases hn
      simp [chExposed, Mem.update, mCh] at hb'; subst hb'; rfl
  have hw : VerifiedCC.C.MInv mCh :=
    ⟨fun b hb => by
      rcases b with _ | _ | _ | _ | _ | b
      all_goals first | (exfalso; revert hb; decide) | simp [mCh],
     fun b blk hb ha => by
       rcases b with _ | _ | _ | _ | _ | b <;> simp [mCh] at hb <;> subst hb <;> first | rfl | simp [chZ] at ha,
     ⟨plCh, by show Mem.Consistent mCh plCh; ch_cases⟩⟩
  have hcl' : ((chExposed 8).freeAll Cont.stop.scopes).ExposeClosure [vCh] hcl.choose := by
    simpa [Cont.scopes, Mem.freeAll] using hcl.choose_spec.1
  have hw₃ := (VerifiedCC.Proof.CStep.exposeClosure_pres hcl') ((VerifiedCC.Proof.CStep.toAbiRet_pres hr8) hw).1
  refine ⟨⟨_, _, ch_toAbi 12 (hv 12 (.inr rfl)), fun ⟨m₃, hc⟩ => chBad_no_closure ?_ hc⟩, fun h => ?_,
    _, _, _, .retOut (fun _ _ _ _ _ h => nomatch h) rfl hr8 hcl' (.done hcl.choose_spec.2)
      (VerifiedCC.Proof.CStep.snapOK_snapOf hw₃.1)⟩
  · exact ⟨rfl, rfl, ⟨true, false, rfl⟩, rfl, rfl, fun b hb => by
      simp [Mem.freeAll, Cont.scopes, chExposed, Mem.update, mCh, show b ≠ 0 by omega, show b ≠ 1 by omega,
        show b ≠ 2 by omega, show b ≠ 3 by omega, show b ≠ 4 by omega]⟩
  have hnr : ¬ SemTests.L2.NoreturnFn actP.fn := by unfold Linked.NoreturnFn; decide
  cases h with
  | retOutUB _ _ _ _ hno => exact hno ⟨_, _, _, ToAbiRet.withAddrs_none hr8⟩
  | retNoreturnUB hn => exact hnr hn
  | retOutShareUB _ _ _ _ hno =>
    exact hno ⟨_, _, _, _, ToAbiRet.withAddrs_none hr8, by simpa [Cont.scopes, Mem.freeAll] using hcl.choose_spec.1⟩
  | retOutMemShareUB _ hd => cases hd

end VerifiedCC.C.SemTestsDeep
