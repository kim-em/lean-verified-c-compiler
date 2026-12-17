/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.C.SemTestsMainArgv

/-!
# Tests: running out of address space (issue #309)

An unrevealed block may have a consistent position above `Mem.addrBound`,
provided it fits the address space on its own (`Block.Fits`); only a
revealed block must lie below the bound, one past its end at most the
bound (`Mem.Consistent`,
docs/C-SEMANTICS.md, *Lazy addresses* and *Restrictions*, 1).

* `Proof.CStep.alloc_consistent` (from any
  memory with a consistent placement whose blocks all lie below `next`,
  of any block that fits alone, provided no recorded comparison reads
  the new block's identifier); `deep_places`: a synthetic memory of
  `2 ^ 50` four-byte allocations, `2 ^ 52` bytes, has a placement
  (`deep_recursion_places`; a placement witness, not an execution of
  `AllocLocals`, and not example B of docs/design/RESOURCE-FAULT.md,
  which is issue #350);
* the first placement premise of `main`'s start, one four-byte
  allocation, holds beside arguments that fill the space below the bound
  (`params_place_beyond`; not a full boot, which is issue #350);
* a revealed block ends at or below the bound: `reveal_below_bound`, and
  so the value of `(long)&x` is at most the bound (`ptrToInt_below_bound`);
* what is left undefined (restriction 1 (b), issue #313): a reveal can
  have no address left below the bound (`reveal_full_none`); the zero
  initialisation of a volatile object (`init_zero_vol_full_ub`), an `asm`
  block (`asm_s0_place_ub`, `asm_place_ub`), a return to the environment
  (`ret_out_share_ub`) and environment responses (`env_read_place_ub`,
  `env_ret_place_ub`; for the guards see `Step.envPlaceUB` and
  `EnvRespOK`) are undefined;
* only when no choice of addresses succeeds: a read for which an
  `EnvOps` succeeds is not `Step.envPlaceUB`'s undefined behaviour
  (`env_read_no_place_ub`), and a return that
  one conversion completes though another does not is not
  `retOutShareUB` (`ret_choice_not_ub`).

The mutants are listed in docs/design/MUTATIONS.md.
-/

namespace VerifiedCC.C.SemTestsDeep

open VerifiedCC.C.Mem

/-! ### Allocation at any depth -/

/-- `n` four-byte objects, aligned to 4, as the `int x;` of `n` frames of
a recursion. -/
def stack : Nat → Mem
  | 0 => Mem.empty
  | n + 1 => ((stack n).alloc 4 4 [] (.object true) .unit).1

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

/-- **Every depth has a placement**: `stack n` has one for every `n`
(through `Proof.CStep.alloc_consistent`, whose premises the proof
establishes). -/
theorem deep_places : ∀ n, ∃ pl, Mem.Consistent (stack n) pl
  | 0 => by
    refine ⟨fun _ => 0, fun _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ h => ?_⟩ <;> simp [stack, Mem.empty] at h
  | n + 1 => by
    obtain ⟨pl, hc⟩ := deep_places n
    obtain ⟨pl', hc', -⟩ := Proof.CStep.alloc_consistent (size := 4) (align := 4) (vr := []) (k := .object true) (o := .unit)
      hc (stack_bounded n) (by decide) (by decide)
      (fun c hc => by rw [stack_constraints n] at hc; cases hc)
    exact ⟨pl', hc'⟩

/-- **`2 ^ 50` four-byte allocations have a placement**: a synthetic
memory (`stack`) of `2 ^ 50` live four-byte objects, `2 ^ 52` bytes, more
than the `2 ^ 47` below the bound, has a consistent placement. It is a
placement witness only: not an execution of `AllocLocals`, and not the
issue's example B (issue #350). -/
theorem deep_recursion_places : (∃ pl, Mem.Consistent (stack (2 ^ 50)) pl) ∧
    Mem.addrBound < 4 * (stack (2 ^ 50)).next := by
  refine ⟨deep_places _, ?_⟩
  rw [stack_next]; decide

/-- **The first placement premise of `main`'s start holds when the
arguments fill the address space** (issue #309): the argument string and
`argv` take every address below `Mem.addrBound` beside `main`'s block
(`SemTestsMainArgv.mFill`), yet one four-byte allocation aligned to 4,
as `argc`'s block, still has a placement, above the bound. This tests
that premise of `BindParams` only, for one allocation; it is not a full
boot (issue #350). -/
theorem params_place_beyond (s : List (BitVec 8)) (hs : s.length = 2 ^ 47 - 19)
    (vr : List (Nat × Nat)) (k : BlockKind) (o : Owner) :
    ∃ pl, Mem.Consistent ((SemTestsMainArgv.mFill s).alloc 4 4 vr k o).1 pl ∧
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
  obtain ⟨pl, hc, hx, -⟩ := Proof.CStep.alloc_consistent (o := o) (vr := vr) (k := k) (size := 4) (align := 4)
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

/-- **A revealed block ends at or below the bound** (base plus size at
most `addrBound`):
the known address of a consistent memory (`Block.Fits`) and a fresh one
(`ValidAddr`) alike. -/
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

/-- **`(long)&x`**: converting a pointer into a block
to an integer reveals the block's address (`Mem.PtrToInt`, `Expose`),
which lies below `Mem.addrBound` with the whole block, as before issue
#309; only unrevealed blocks may be placed above it. So the converted
value, one past the end included (C17 6.5.6p8), is at most the bound,
and it is representable (6.3.2.3p6). -/
theorem ptrToInt_below_bound {m m' : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {off : Nat}
    {v : BitVec 64} (hc : Mem.Consistent m pl) (hb : m.blocks b = some blk) (h : m.PtrToInt (.blk b off) m' v) :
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
    exposed := true, born := 0, died := none, volatile := [] }

/-- A live one-byte object, not revealed. -/
def oneBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, volatile := [] }

def mFullR : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk else if b = 1 then some oneBlk else none, next := 2, clock := 1,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **A reveal with no address left is not a step** (restriction 1 (b),
issue #313): the memory has a placement, `oneBlk` above the bound, but
its address cannot be revealed, as every address below the bound but 0
is `fullBlk`'s. -/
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

/-- A live `volatile int` (block 1), not revealed, beside `fullBlk`. -/
def mFullV : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk
      else if b = 1 then some { oneBlk with size := 4, align := 4, volatile := [(0, 4)] } else none,
    next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **The zero initialisation of a volatile object with no address left
is undefined** (`Step.initZeroVolUB`, restriction 1 (b)): its write
needs the object's address, and every address below the bound but 0 is
`fullBlk`'s. -/
theorem init_zero_vol_full_ub (E : EnvSpec) (log : List Event) (rest : List CFrontend.Ast.InitStep) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step (SemTestsMainArgv.LAV) E log (.stmt .null (.initRest 1 SemTestsMainArgv.volIntTy (.zero #[] :: rest) k) a stk mFullV)
      none .wrong := by
  refine .initZeroVolUB rfl rfl (fun h => (h : False)) rfl rfl rfl (by decide) rfl
    (fun h => by cases h) ?_
  rintro ⟨m₁, base, h⟩
  cases h with
  | known hb _ ha => simp [mFullV, Mem.update] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFullV, Mem.update] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have := hd 0 fullBlk 1 (by decide) (by simp [mFullV, Mem.update]) rfl trivial
    simp [fullBlk, Mem.setBytes, Mem.addrBound] at h1 this
    omega

/-! ### The other fallbacks of a failed placement (issue #309)

Each new rule fires beside revealed blocks that fill the space below the
bound. -/

/-- No more addresses can be revealed in `mFullR`: every reveal is of
`fullBlk`, which has its address. -/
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

/-- And `mFullR` is never completely placed: `oneBlk` has no address. -/
theorem full_not_placed : ¬ ∃ m₀, Mem.RevealMore mFullR m₀ ∧ m₀.AllPlaced := by
  rintro ⟨m₀, hr, hp⟩
  rw [revealMore_full hr] at hp
  have := hp 1 oneBlk rfl rfl
  simp [oneBlk] at this

/-- **An `asm` statement without operands with no complete placement is
undefined** (`Step.asmS0PlaceUB`, restriction 1 (b), issue #309). -/
theorem asm_s0_place_ub (L : Linked) (E : EnvSpec) (log : List Event) (info : CFrontend.Ast.AsmInfo)
    (k : Cont) (a : Act) (stk : List Frame) :
    Step L E log (.stmt (.asm info #[] #[]) k a stk mFullR) none .wrong :=
  .asmS0PlaceUB rfl full_not_placed

/-- **An `asm` continuation with no complete placement is undefined**
(`Step.asmPlaceUB`, restriction 1 (b), issue #309): a synthetic
continuation with one finished slot, whatever `outs` and `ins` are. -/
theorem asm_place_ub (L : Linked) (E : EnvSpec) (log : List Event) (info : CFrontend.Ast.AsmInfo)
    (outs ins : Array CFrontend.Ast.Expr) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step L E log (.expr (.loc (.blk 0 0) []) (.asmOp info outs ins [none] 0) k a stk mFullR) none .wrong :=
  .asmPlaceUB (rs := [.loc (.blk 0 0) []]) rfl rfl full_not_placed

/-- A revealed block filling `[1, 2 ^ 47 - 8)`, shared. -/
def bigSh : Block :=
  { size := Mem.addrBound - 9, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, volatile := [], shared := true }

/-- A shared eight-byte object at `2 ^ 47 - 8` holding a pointer to block
2, stored whole. -/
def ptrSh : Block :=
  { size := 8, align := 8, contents := fun i => .frag (.blk 2 0) i, alive := true, addr := some (Mem.addrBound - 8),
    exposed := true, born := 0, died := none, volatile := [], shared := true }

/-- `bigSh`, `ptrSh`, and the one-byte object `ptrSh` points to (block 2),
not revealed and not shared. -/
def mSh : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some ptrSh else if b = 2 then some oneBlk
      else none, next := 3, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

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
  ⟨⟨oneBlk, rfl, rfl⟩, .inr (.inr ⟨1, ptrSh, 0, rfl, rfl, rfl, by decide, ⟨.blk 2 0, by decide, .inl ⟨0, rfl⟩⟩⟩)⟩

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

/-- **Returning to the environment when what it can reach cannot be
shared is undefined** (`Step.retOutShareUB`, restriction 1 (b), issue
#309): a synthetic return of the `int` 0 to the environment, which
converts, but the object `ptrSh` points to has no address left. -/
theorem ret_out_share_ub (E : EnvSpec) (log : List Event) :
    Step SemTests.L2 E log (.ret (.int 0) .stop SemTests.actA [] mSh) none .wrong :=
  .retOutShareUB (fun _ _ _ _ _ h => by cases h) rfl ⟨_, _, .val (.int rfl)⟩ fun ⟨m₁, r, m₃, hto, hcl⟩ => by
    cases hto with
    | val h =>
      cases h with
      | int _ => exact mSh_no_closure _ ⟨m₃, by simpa [Cont.scopes, Mem.freeAll] using hcl⟩

/-- A shared eight-byte block at `2 ^ 47 - 8` whose first byte is one
fragment of a pointer to block 2 and whose other bytes are integers. A
lone fragment is not a pointer, so the call's sharing closure does not
reach block 2 through it (`Mem.WordReach`). The byte is shared, but no
read of it succeeds: exposing the fragment needs block 2's address. -/
def fragSh : Block := { ptrSh with contents := fun i => if i = 0 then .frag (.blk 2 0) 0 else .int 0 }

/-- `mSh` with `fragSh` in place of `ptrSh`. -/
def mFr : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragSh else if b = 2 then some oneBlk
      else none, next := 3, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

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

/-- The byte at `2 ^ 47 - 8`, the fragment of the pointer to the object,
cannot be exposed: the object has no address left. -/
theorem mFr_no_expose (i : Nat) : ¬ ∃ m₁, Mem.ExposeFrags mFr [.frag (.blk 2 0) i] m₁ := by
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

/-- `Mem.ByteMayRead` holds of `mFr`'s fragment for every `v`: the
witness places block 2 at `2 ^ 48 + v` (for the conditions it meets,
see `Mem.Consistent`). -/
theorem mFr_may_read (v : BitVec 8) : Mem.ByteMayRead mFr (.frag (.blk 2 0) 0) v := by
  refine ⟨fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else 2 ^ 48 + v.toNat,
    ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mFr] at hc⟩, ?_⟩
  · rcases b with _ | _ | _ | b <;> simp [mFr] at hb <;> subst hb <;>
      simp [bigSh, fragSh, ptrSh, oneBlk, Block.Fits, Mem.addrBound] <;> omega
  · rcases b with _ | _ | _ | b <;> rcases b' with _ | _ | _ | b' <;> simp [mFr] at hb hb' hne <;> subst hb hb' <;>
      simp [bigSh, fragSh, ptrSh, oneBlk, Mem.addrBound] <;> omega
  · apply BitVec.eq_of_toNat_eq
    simp only [Mem.norm, locOf, Nat.add_zero]
    rw [byte0_toNat]
    simp only [show (2 : BlockId) ≠ 0 by decide, show (2 : BlockId) ≠ 1 by decide, ite_false]
    have := v.isLt
    omega

/-- A pending call of `g`, returning `int`. -/
def gFrame (c : ExprCont) (k : Cont) (a : Act) : Frame := .pending "g" [] [] SemTests.intTy (.hole []) c k a

/-- **An environment read that needs an address the units have no room
for is undefined** (`Step.envPlaceUB`, restriction 1 (b), issue #309).
This is a step witness from a synthetic waiting state. During a call to
`g`, the environment reads the shared byte at `2 ^ 47 - 8`, the lone
fragment of a pointer to an object with no address left, and its
contract allows that. -/
theorem env_read_place_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    Step SemTests.L2 {} log (.wait [gFrame c k a] mFr) (some (.envStep [.read (Mem.addrBound - 8) v])) .wrong := by
  refine .envPlaceUB rfl trivial ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (.readExpose mFr_shared_at
    (fun p i hm _ => by
      simp only [fragSh, List.mem_singleton] at hm; cases hm; exact ⟨oneBlk, rfl, by decide⟩)
    (mFr_may_read v) fun ⟨m₁, he⟩ => ?_)
    fun ⟨m', h⟩ => ?_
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

/-- **A step of a call needs a pending call, also to be undefined**
(`EnvRespOK`, issue #309): with no call pending, the read of `mFr`'s
fragment that `env_read_place_ub` makes undefined during a call of `g`
is no undefined step (mutant `rf-envresp-pending`). -/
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
def boolQ : CFrontend.Ast.QualType := .mk (.int .bool) {} none

/-- A pending call of `g`, returning `_Bool`. -/
def gBoolFrame (c : ExprCont) (k : Cont) (a : Act) : Frame := .pending "g" [] [] boolQ (.hole []) c k a

/-- **A response that passes no value of its type is not undefined**
(`EnvRespOK` reads the payload, `OfAbiRet`, issue #309): a return of 2
for a `_Bool`, whose operations make the same failing read, is the
environment's violation or impossible, never undefined (mutant
`rf-envresp-decode`). -/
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
  | extRetNoreturnUB _ hops => exact mFr_no_envOps v ⟨_, hops⟩

/-- **A return whose operations make the failing read is undefined**
(`Step.envPlaceUB` through `EnvRespOK`'s return case, issue #309): the
pending call of `g` returns the `_Bool` 1, which decodes, with the read
of `env_read_place_ub`. -/
theorem env_ret_place_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    Step SemTests.L2 {} log (.wait [gBoolFrame c k a] mFr)
      (some (.extRet (some (.mk 8 1)) [.read (Mem.addrBound - 8) v])) .wrong :=
  .envPlaceUB rfl trivial ⟨rfl, _, _, _, _, _, _, _, _, _, rfl, _, _, .val (.bool (by decide))⟩
    (.readExpose mFr_shared_at
      (fun p i hm _ => by
        simp only [fragSh, List.mem_singleton] at hm; cases hm; exact ⟨oneBlk, rfl, by decide⟩)
      (mFr_may_read v) fun ⟨m₁, he⟩ => mFr_no_expose _ ⟨m₁, by simpa [fragSh] using he⟩)
    (mFr_no_envOps v)

/-! ### A read whose closure has no address left (`EnvPlaceFail.readClosure`)

Revealed shared blocks fill `[1, 8)` and `[16, 2 ^ 47)`; the high one's
first byte is a lone fragment of a pointer to `x` (block 2, eight bytes
aligned to 8), which holds a pointer to `y` (block 3, the same), stored
whole. Neither is revealed, and both need the hole `[8, 16)`, so the
memory has no bounded placement. Reading the fragment reveals `x` at 8,
its only address, and exposes it; the closure must then share `x`, and
so `y`, which has no address left. -/

def rcL : Block :=
  { size := 7, align := 1, contents := fun _ => .undef, alive := true, addr := some 1, exposed := true,
    born := 0, died := none, volatile := [], shared := true }

def rcH : Block :=
  { size := Mem.addrBound - 16, align := 1, contents := fun i => if i = 0 then .frag (.blk 2 0) 0 else .int 0,
    alive := true, addr := some 16, exposed := true, born := 0, died := none, volatile := [], shared := true }

def rcX : Block :=
  { size := 8, align := 8, contents := fun i => .frag (.blk 3 0) i, alive := true, addr := none,
    exposed := false, born := 0, died := none, volatile := [] }

def rcY : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, volatile := [] }

def mRc : Mem :=
  { blocks := fun b => if b = 0 then some rcL else if b = 1 then some rcH else if b = 2 then some rcX
      else if b = 3 then some rcY else none,
    next := 4, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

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

/-- `x` at 8, `y` above the bound. -/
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

/-- `mRc` once `x` is revealed at 8 and exposed, shared or not yet. -/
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

/-- Once `x` is at 8 and exposed, the closure cannot share everything. -/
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
        ⟨.blk 3 0, by decide, .inl ⟨0, rfl⟩⟩⟩)⟩ h3
      simp [rcY] at this
  | step hs _ ih => intro h; exact ih (rcBad_step h hs)

/-- `mRc` with `x` revealed at 8 and exposed. -/
def mRcX : Mem :=
  (mRc.update 2 { rcX with addr := some 8 }).update 2 { rcX with addr := some 8, exposed := true }

theorem rc_expose_ok : Mem.ExposeFrags mRc [.frag (.blk 2 0) 0] mRcX :=
  .fragLive ⟨rcX, rfl, rfl⟩
    (.blk rfl (by decide) (.mk (blk := { rcX with addr := some 8 }) (.fresh rfl rfl rfl rc_valid8) (by simp [Mem.update])))
    .nil

theorem rcBad_mRcX : RcBad mRcX :=
  ⟨rfl, rfl, ⟨false, rfl⟩, rfl, fun b hb => by
    simp [mRcX, Mem.update, mRc, show b ≠ 0 by omega, show b ≠ 1 by omega, show b ≠ 2 by omega,
      show b ≠ 3 by omega]⟩

/-- Reading the fragment exposes `x` at 8, its only address. -/
theorem rc_expose {m₁ : Mem} (h : Mem.ExposeFrags mRc [.frag (.blk 2 0) 0] m₁) : RcBad m₁ := by
  cases h with
  | fragLive _ hp hrest =>
    simp only [Mem.norm] at hp
    cases hp with
    | @blk _ _ _ a _ hb _ he =>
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
theorem rc_byte {m : Mem} (h : RcBad m) : m.intByte (.frag (.blk 2 0) 0) = some 8 := by
  obtain ⟨-, -, ⟨s, h2⟩, -, -⟩ := h
  simp [Mem.intByte, Mem.ptrAddr, Mem.norm, h2, rcX]
  decide

/-- **An environment read whose closure has no address left is
undefined** (`EnvPlaceFail.readClosure`, `Step.envPlaceUB`, restriction
1 (b), issue #309): during a call to `g`, the environment reads the byte
at 16, the lone fragment of `&x`, as 8, the byte exposing `x` gives; the
closure must then share `y`, which has no address left. -/
theorem env_read_closure_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) :
    Step SemTests.L2 {} log (.wait [gFrame c k a] mRc) (some (.envStep [.read 16 8])) .wrong := by
  refine .envPlaceUB rfl trivial ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    (.readClosure (b := 1) (blk := rcH) (base := 16) ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by
      simp [rcH, Mem.addrBound]⟩ rc_expose_ok (.inl (rc_byte rcBad_mRcX))
      fun ⟨m', h⟩ => rcBad_no_closure rcBad_mRcX h) fun ⟨m', h⟩ => ?_
  cases h with
  | read hr _ =>
    obtain ⟨b, blk, base, m₁, hsa, he, -, hcl⟩ := hr
    obtain ⟨rfl, rfl, rfl⟩ := rc_sharedAt hsa
    exact rcBad_no_closure (rc_expose he) hcl

/-- **A read that disagrees with the byte exposure gives is not
undefined** (`EnvPlaceFail.readClosure` asks `ReadOK`'s byte value,
issue #309): the same read reporting any byte but 8 is not undefined
(mutant `rf-envplace-closure-byte`). -/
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
      rcases hb with hb | hb <;> rw [show rcH.contents (16 - 16) = .frag (.blk 2 0) 0 from rfl, h8] at hb
      · exact hv (Option.some.inj hb).symm
      · cases hb
    | read _ hr => cases hr

/-- `fragSh` with its fragment two bytes into block 2, beyond the end of
that one-byte object. -/
def fragOob : Block := { ptrSh with contents := fun i => if i = 0 then .frag (.blk 2 2) 0 else .int 0 }

def mOob : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragOob else if b = 2 then some oneBlk
      else none, next := 3, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- Exposing the fragment fails at `PtrToInt`'s offset check. -/
theorem mOob_no_expose : ¬ ∃ m₁, mOob.ExposeFrags [.frag (.blk 2 2) 0] m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | fragLive _ hp _ =>
    cases hp with
    | blk hb hle _ => simp [mOob] at hb; subst hb; simp [oneBlk] at hle
  | fragDead hnl => exact hnl ⟨oneBlk, rfl, rfl⟩
  | other h => exact h _ _ rfl

/-- The only shared byte at `2 ^ 47 - 8` is `fragOob`'s first. -/
theorem oob_sharedAt {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt mOob (Mem.addrBound - 8) b blk base) : blk.contents (Mem.addrBound - 8 - base) = .frag (.blk 2 2) 0 := by
  obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := h
  rcases b with _ | _ | _ | b
  · simp [mOob] at hb; subst hb; simp [bigSh] at ha; subst ha; simp [bigSh, Mem.addrBound] at hlt
  · simp [mOob] at hb; subst hb; simp [fragOob, ptrSh] at ha; subst ha; simp [fragOob]
  · simp [mOob] at hb; subst hb; simp [oneBlk] at hsh
  · simp [mOob] at hb

/-- **An environment read of a fragment beyond its block is not
undefined** (`EnvPlaceFail.readExpose` asks `FragsInBlock`, issue
#309): the exposure fails at the offset check, which is no exhaustion,
so the response is not `envPlaceUB` (mutant `rf-envplace-inblock`). -/
theorem env_read_oob_not_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (v : BitVec 8) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mOob) (some (.envStep [.read (Mem.addrBound - 8) v])) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ hf _ =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf with
    | readExpose hsa hfr _ _ =>
      rw [oob_sharedAt hsa] at hfr
      obtain ⟨blk, hb, hle⟩ := hfr (.blk 2 2) 0 (List.mem_singleton_self _) ⟨oneBlk, rfl, rfl⟩
      simp [mOob] at hb; subst hb; simp [oneBlk] at hle
    | readClosure hsa hex _ _ => rw [oob_sharedAt hsa] at hex; exact mOob_no_expose ⟨_, hex⟩
    | read hr _ =>
      obtain ⟨b, blk, base, m₁, hsa, hex, -⟩ := hr
      rw [oob_sharedAt hsa] at hex; exact mOob_no_expose ⟨_, hex⟩

/-- `oneBlk` grown to eight bytes aligned to 8: every address it can
take is a multiple of 8. -/
def alBlk : Block := { oneBlk with size := 8, align := 8 }

/-- `mFr` with `alBlk` as block 2: still no address left below the
bound for it. -/
def mFr8 : Mem :=
  { blocks := fun b => if b = 0 then some bigSh else if b = 1 then some fragSh else if b = 2 then some alBlk
      else none, next := 3, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The only shared byte at `2 ^ 47 - 8` of `mFr8` is `fragSh`'s first. -/
theorem fr8_sharedAt {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt mFr8 (Mem.addrBound - 8) b blk base) : blk.contents (Mem.addrBound - 8 - base) = .frag (.blk 2 0) 0 := by
  obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := h
  rcases b with _ | _ | _ | b
  · simp [mFr8] at hb; subst hb; simp [bigSh] at ha; subst ha; simp [bigSh, Mem.addrBound] at hlt
  · simp [mFr8] at hb; subst hb; simp [fragSh, ptrSh] at ha; subst ha; simp [fragSh]
  · simp [mFr8] at hb; subst hb; simp [alBlk, oneBlk] at hsh
  · simp [mFr8] at hb

theorem mFr8_no_expose : ¬ ∃ m₁, mFr8.ExposeFrags [.frag (.blk 2 0) 0] m₁ := by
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

/-- **A read of a byte no placement gives is not undefined**
(`EnvPlaceFail.readExpose` asks `ByteMayRead`, issue #309): block 2 of
`mFr8` is aligned to 8, so the first byte of its address is a multiple
of 8 in every consistent placement, and a read reporting 1 there is
impossible, not `envPlaceUB` (mutant `rf-envplace-expose-byte`). -/
theorem env_read_expose_wrong_byte (log : List Event) (c : ExprCont) (k : Cont) (a : Act) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mFr8) (some (.envStep [.read (Mem.addrBound - 8) 1])) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ hf _ =>
    simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf with
    | readExpose hsa _ hmay _ =>
      rw [fr8_sharedAt hsa] at hmay
      obtain ⟨pl, ⟨hpl, -, -⟩, hv⟩ := hmay
      have h2 := (hpl 2 alBlk rfl).1
      have hv' := congrArg BitVec.toNat hv
      simp only [Mem.norm, locOf, Nat.add_zero] at hv'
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
    born := 0, died := none, volatile := [], shared := true }

def mInt : Mem :=
  { blocks := fun b => if b = 0 then some intSh else none, next := 1, clock := 1, vaSlots := fun _ _ => none,
    vaLive := fun _ _ => false }

/-- **A read for which an `EnvOps` succeeds steps to no `.wrong`**
(`Step.envPlaceUB` asks that no `EnvOps` succeed, issue #309): the proof
gives the `EnvOps` witness for `mInt` (see `Mem.ReadOK`). -/
theorem env_read_no_place_ub (log : List Event) (c : ExprCont) (k : Cont) (a : Act) :
    ¬ Step SemTests.L2 {} log (.wait [gFrame c k a] mInt) (some (.envStep [.read 1 7])) .wrong := by
  intro h
  have hok : ∃ m₁, mInt.EnvOps ({} : EnvSpec).imageArea [.read 1 7] m₁ :=
    ⟨_, .read ⟨0, intSh, 1, mInt, ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, .other (fun _ _ h => by cases h) .nil,
      .inl rfl, .done fun b blk _ hb => by
        rcases b with _ | b
        · simp [mInt] at hb; subst hb; rfl
        · simp [mInt] at hb⟩ .nil⟩
  cases h with
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn hok

/-! ### A return that one conversion completes (`Step.retOutShareUB`)

Revealed shared blocks fill `[1, 8)` and `[24, 2 ^ 47)`. `x` (block 2,
eight bytes aligned to 1) holds a pointer to `y` (block 3, eight bytes
aligned to 8), stored whole; neither is revealed. Block 4, sixteen bytes
aligned to 16, is dead but was alive with them (born 0, died 1), so a
placement keeps it apart from them, and it has no room below the bound:
the memory has no bounded placement, and `x` may be revealed at any
base from 8 to 16, inside the hole `[8, 24)`. Returning `&x` reveals `x`, then shares `y`. If `x`
went to 8, `y` goes to 16; if it went to 12, `y` has no room. -/

def chL : Block :=
  { size := 7, align := 1, contents := fun _ => .undef, alive := true, addr := some 1, exposed := true,
    born := 0, died := none, volatile := [], shared := true }

def chH : Block :=
  { size := Mem.addrBound - 24, align := 1, contents := fun _ => .undef, alive := true, addr := some 24,
    exposed := true, born := 0, died := none, volatile := [], shared := true }

def chX : Block :=
  { size := 8, align := 1, contents := fun i => .frag (.blk 3 0) i, alive := true, addr := none,
    exposed := false, born := 0, died := none, volatile := [] }

def chY : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, volatile := [] }

def chZ : Block :=
  { size := 16, align := 16, contents := fun _ => .undef, alive := false, addr := none, exposed := false,
    born := 0, died := some 1, volatile := [] }

def mCh : Mem :=
  { blocks := fun b => if b = 0 then some chL else if b = 1 then some chH else if b = 2 then some chX
      else if b = 3 then some chY else if b = 4 then some chZ else none,
    next := 5, clock := 2, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The value returned: `&x`. -/
def vCh : Val := .ptr (.blk 2 0)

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

/-- The placement with `x` at 12, `y` and block 4 above the bound. -/
def plBad (b : BlockId) : Nat :=
  if b = 0 then 1 else if b = 1 then 24 else if b = 2 then 12 else if b = 3 then Mem.addrBound
    else Mem.addrBound + 16

/-- Consistency of a placement of `mCh`, or of `mCh` with some blocks
updated, by cases on its blocks. -/
macro "ch_cases" : tactic => `(tactic|
  (refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [Mem.update, mCh] at hc⟩
   · rcases b with _ | _ | _ | _ | _ | b <;> simp [Mem.update, mCh] at hb <;> subst hb <;>
       simp [plCh, plBad, chL, chH, chX, chY, chZ, Block.Fits, Mem.addrBound]
   · rcases b with _ | _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | _ | b' <;>
       simp [Mem.update, mCh] at hb hb' hne <;> subst hb hb' <;>
       simp [plCh, plBad, chL, chH, chX, chY, chZ, Mem.addrBound]))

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

/-- Once `x` is at 12, what `&x` reaches cannot all be shared. -/
theorem chBad_no_closure {m m₃ : Mem} (h : ChBad m) (hc : m.ExposeClosure [vCh] m₃) : False := by
  revert h
  induction hc with
  | done hd =>
    intro h
    obtain ⟨-, -, ⟨e, s, h2⟩, h3, -, -⟩ := h
    cases s
    · have := hd 2 _ ⟨⟨_, h2, rfl⟩, .inr (.inl ⟨vCh, List.mem_singleton_self _, .inl ⟨0, rfl⟩⟩)⟩ h2
      cases this
    · cases e <;>
      · have := hd 3 _ ⟨⟨_, h3, rfl⟩, .inr (.inr ⟨2, _, 0, h2, rfl, rfl, by decide,
          ⟨.blk 3 0, by decide, .inl ⟨0, rfl⟩⟩⟩)⟩ h3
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

/-- **A return is `retOutShareUB` only if no conversion is followed by a
closure** (`Step.retOutShareUB` is existential, restriction 1 (b), issue
#309): returning `&x` from `mCh` to the environment may reveal `x` at
12, after which `y` cannot be shared, or at 8, after which it can. The
return, from a function that is not `_Noreturn`, is not undefined, and
returning at 8 is a step (mutant `rf-retoutshare-demonic`). -/
theorem ret_choice_not_ub (E : EnvSpec) (log : List Event) :
    (∃ m₁ r, ToAbiRet SemTests.L2 (SemTests.L2.comps actP.unit) (SemTests.L2.enums actP.unit) mCh
        actP.fn.type.ret.ty.nonAtomic vCh m₁ r ∧ ¬ ∃ m₃, (m₁.freeAll Cont.stop.scopes).ExposeClosure [vCh] m₃) ∧
      ¬ Step SemTests.L2 E log (.ret vCh .stop actP [] mCh) none .wrong ∧
      ∃ r s, Step SemTests.L2 E log (.ret vCh .stop actP [] mCh) (some (.retOut r)) s := by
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
  have hcl : ∃ m₃, (chExposed 8).ExposeClosure [vCh] m₃ := by
    refine ⟨_, .step (.mk (b := 2) ⟨⟨_, rfl, rfl⟩, .inr (.inl ⟨vCh, List.mem_singleton_self _, .inl ⟨0, rfl⟩⟩)⟩ rfl rfl
      (.mk (.known rfl rfl rfl) rfl)) (.step (.mk (b := 3) (blk := chY) ?_ rfl rfl
      (.mk (blk := { chY with addr := some 16 }) (.fresh (blk := chY) (a := 16) rfl rfl rfl ?_) rfl)) (.done ?_))⟩
    · exact ⟨⟨_, rfl, rfl⟩, .inr (.inr ⟨2, _, 0, rfl, rfl, rfl, by decide, ⟨.blk 3 0, by decide, .inl ⟨0, rfl⟩⟩⟩)⟩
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
  refine ⟨⟨_, _, ch_toAbi 12 (hv 12 (.inr rfl)), fun ⟨m₃, hc⟩ => chBad_no_closure ?_ hc⟩, fun h => ?_,
    _, _, .retOut (fun _ _ _ _ _ h => nomatch h) hr8 (by simpa [Cont.scopes, Mem.freeAll] using hcl.choose_spec)⟩
  · exact ⟨rfl, rfl, ⟨true, false, rfl⟩, rfl, rfl, fun b hb => by
      simp [Mem.freeAll, Cont.scopes, chExposed, Mem.update, mCh, show b ≠ 0 by omega, show b ≠ 1 by omega,
        show b ≠ 2 by omega, show b ≠ 3 by omega, show b ≠ 4 by omega]⟩
  have hnr : ¬ SemTests.L2.NoreturnFn actP.fn := by unfold Linked.NoreturnFn; decide
  cases h with
  | retOutUB _ _ _ hno => exact hno ⟨_, _, hr8⟩
  | retNoreturnUB hn => exact hnr hn
  | retOutShareUB _ _ _ hno => exact hno ⟨_, _, _, hr8, by simpa [Cont.scopes, Mem.freeAll] using hcl.choose_spec⟩

end VerifiedCC.C.SemTestsDeep
