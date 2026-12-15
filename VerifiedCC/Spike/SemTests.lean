/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Spike.Lang

/-!
# Regression tests of the source semantics, independent of the proofs

These tests import only the definitions (`Spike.Mem`, `Spike.Lang`), so
that a change to a definition is checked by them even when it also breaks
a proof downstream (the bridge proofs reject most changes first, and a
test behind them would never be reached). `scripts/mutation-check.sh`
checks that each rejects its mutation (docs/design/MUTATIONS.md):

* `one_byte_no_alias` (alignment): one past the end of a one-byte object
  is never the start of another;
* `huge_unplaceable` (no wrap): an object of `2 ^ 64 - 8` bytes has no
  placement;
* `no_block_at_zero` (nonzero): no block is revealed at address 0;
* `dead_block_constrains` (lifetimes): a block cannot be revealed at the
  address of a block that was alive with it, even once that one is dead;
* `observed_eq_constrains` (`observe`, `Consistent`): after `p == q`
  returned `true`, every consistent placement makes them equal;
* `huge_scope_only_ub` (`Step.scope`): the only step of a scope whose
  object cannot be placed is to UB;
* `env_read_sees_byte` (`ReadOK`): an environment read of a shared
  integer byte sees that byte;
* `amb_copy_sub_only_ub` (`commit`, `norm`): once a dereference through one
  copy of an ambiguous pointer has picked the second block, subtracting
  through another copy has no normal successor; `amb_recast_sub` (`bumpAmb`):
  a second cast of the same integer is a fresh ambiguity, and subtracting
  from it still picks the first block;
* `held_reload_sub_only_ub` (`Decode.ptrWhole`): an ambiguous pointer
  stored in memory and reloaded whole after another copy picked the second
  block shares that pick, so subtracting from it has no normal successor;
* `ret_local_top` (`Step.retTop`): returning the address of a local object
  to the environment converts it while the object is alive;
* `call_undef_arg_only_ub` (`Step.call`): a call passing an uninitialised
  variable has only the UB step, even to a function that ignores its
  parameter (`call_undef_arg_ub`: that step exists; `call_int_arg_steps`:
  the same call with an integer argument is defined); `ret_mixed_only_ub`
  (`Step.ret`): returning a partly indeterminate value into the unit has
  only the UB step; `copy_undef_defined`: copying an uninitialised variable
  stays defined;
* `ite_live_ptr_only_true`, `ite_null_only_false`, `loop_dangling_ptr_only_ub`
  (`Mem.ptrTruth`, `evalCond`): a condition on a live pointer is true, on
  the null pointer false, on a dangling pointer undefined;
  `scope_zero_only_ub` (`MemOpUndefined`): a zero-size object is undefined;
* `env_write_upper_keeps_amb` (`EnvAccesses`): an environment write to the
  upper candidate of an ambiguous pointer does not resolve the unit's
  copies, so the unit's `q - 1` afterwards is defined (a decision of the
  twelfth review, docs/design/MEMORY-SPIKE.md);
* `overwrite_reload_no_access` (`Decode.ptrInts`, `RevealFrags`): a
  pointer-typed load exposes nothing, so overwriting one byte of a stored
  pointer to an unexposed object and reloading it gives no access to the
  object; `bytecopy_reload_access`: a byte-wise copy through character
  reads exposes it first, and its reload does give access (twentieth
  review);
* `zero_block_cast_one` (`IntToPtr.two`): casting the address of the one
  exposed zero-size object gives that object only, not an ambiguity of the
  object with itself (twenty-first review);
* `unsolicited_extRet_no_step` (`EnvViolation`): a return from the
  environment with no external call pending has no step, even when its
  access is outside shared memory, while the same response to a pending
  call is a contract violation; `callIn_internal_no_step`: likewise a call
  in while the unit is inside an internal call (twenty-fourth review).
-/

namespace VerifiedCC.Spike.SemTests

open VerifiedCC.Sem

/-- Two unrevealed one-byte objects. -/
def twoBytes : Mem := ((Mem.empty.alloc 1).1.alloc 1).1

/-- One past the end of a one-byte object is 1 modulo 8, the start of
another 0 modulo 8: no placement makes them equal. -/
theorem one_byte_no_alias : ¬ Mem.MayAlias twoBytes (.blk 0 1) (.blk 1 0) := by
  rintro ⟨pl, ⟨hblk, -, -⟩, he⟩
  have h0 := (hblk 0 _ rfl).1
  have h1 := (hblk 1 _ rfl).1
  have he' : pl 0 + 1 = pl 1 + 0 := of_decide_eq_true he
  simp only [blockAlign] at h0 h1
  omega

/-- An object of `2 ^ 64 - 8` bytes: aligned and nonzero, it is at 8 or
above, so its end does not fit in 64 bits. -/
theorem huge_unplaceable : ¬ ∃ pl, Mem.Consistent (Mem.empty.alloc (2 ^ 64 - 8)).1 pl := by
  rintro ⟨pl, hblk, -, -⟩
  obtain ⟨h8, hpos, hlt, -⟩ := hblk 0 _ rfl
  simp only [blockAlign] at h8 hlt
  omega

/-- A fresh block is never revealed at address 0 (the null pointer). -/
theorem no_block_at_zero (m' : Mem) : ¬ Mem.Reveal (Mem.empty.alloc 8).1 0 m' 0 := by
  intro h
  cases h with
  | known hb _ ha => simp [Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; cases ha
  | fresh _ _ _ hv => exact absurd hv.2.1 (by decide)

/-- An unrevealed live 8-byte block, born at time 0. -/
def liveBlk : Block :=
  { size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none }

/-- A dead 8-byte block, born at time 1, died at 2, revealed at 16. -/
def deadBlk : Block :=
  { size := 8, contents := fun _ => .undef, alive := false, addr := some 16, exposed := true, born := 1,
    died := some 2 }

/-- Block 0 is `liveBlk`, block 1 `deadBlk`: their lifetimes overlapped. -/
def deadNeighbour : Mem :=
  { blocks := fun b => if b = 0 then some liveBlk else if b = 1 then some deadBlk else none,
    next := 2, clock := 3 }

/-- Block 0 cannot be revealed where block 1 was: they were alive at the
same time, so they are disjoint in every placement. -/
theorem dead_block_constrains (m' : Mem) : ¬ Mem.Reveal deadNeighbour 0 m' 16 := by
  intro h
  cases h with
  | known hb _ ha => simp [deadNeighbour] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [deadNeighbour] at hb; subst hb
    have := hv.2.2.2.1 1 deadBlk 16 (by decide) (by simp [deadNeighbour]) rfl
      (by simp [Mem.lifetimesOverlap, deadBlk, liveBlk])
    simp [liveBlk, deadBlk] at this

/-- Two unrevealed 8-byte objects, after `&A[8] == &B[0]` returned `true`. -/
def twoWordsEq : Mem := (((Mem.empty.alloc 8).1.alloc 8).1).observe (.blk 0 8) (.blk 1 0) true

/-- Every consistent placement of `twoWordsEq` puts `B` right after `A`. -/
theorem observed_eq_constrains (pl : BlockId → Nat) (hc : Mem.Consistent twoWordsEq pl) : pl 0 + 8 = pl 1 := by
  have := hc.2.2 ⟨.blk 0 8, .blk 1 0, true⟩ (by simp [twoWordsEq, Mem.observe])
  simpa [Mem.locOf] using of_decide_eq_true this

/-- A scope whose object cannot be placed has only the UB step. -/
theorem huge_scope_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (x : Var)
    (body : Stmt) (k : Cont) (env : Locals) (stk : List Frame) (e : Option Event) (s : State) :
    Step fm P genv (.run (.scope x (2 ^ 64 - 8) body) k env stk Mem.empty) e s → s = .wrong := by
  intro h
  cases h with
  | memUB => rfl
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | scope _ hpl => exact absurd hpl huge_unplaceable

/-- The shared byte of `oneByte`: address 8, holding 5. -/
def oneByteBlk : Block :=
  { size := 1, contents := fun _ => .int 5, alive := true, addr := some 8, exposed := true, born := 0,
    died := none, shared := true }

/-- One shared live byte at address 8, holding 5. -/
def oneByte : Mem := { blocks := fun b => if b = 0 then some oneByteBlk else none, next := 1, clock := 1 }

/-- The environment cannot read 6 from the shared byte holding 5. -/
theorem env_read_sees_byte (m' : Mem) : ¬ Mem.ReadOK oneByte 8 6 m' := by
  rintro ⟨b, blk, base, m₁, ⟨hb, -, -, ha, -, -⟩, hef, hv, -⟩
  by_cases h0 : b = 0
  · subst h0
    simp [oneByte] at hb; subst hb
    simp only [oneByteBlk, Option.some.injEq] at ha; subst ha
    cases hef with
    | other _ hn =>
      cases hn
      simp [Mem.intByte, oneByteBlk] at hv
  · simp [oneByte, h0] at hb

/-! ### The ambiguity invariant (docs/design/MEMORY-SPIKE.md, *First use picks one*) -/

/-- Two live exposed 8-byte objects, `A` (block 0) at 8 and `B` (block 1)
right after it at 16, each holding zeros. -/
def ambBlk (a : Nat) : Block :=
  { size := 8, contents := fun _ => .int 0, alive := true, addr := some a, exposed := true, born := 0,
    died := none }

def ambMem : Mem :=
  { blocks := fun b => if b = 0 then some (ambBlk 8) else if b = 1 then some (ambBlk 16) else none,
    next := 2, clock := 2 }

theorem ambMem_cand (b : BlockId) (blk : Block) (a : Nat) (m : Mem) (hm : m.blocks = ambMem.blocks)
    (h : Mem.Cand m 16 b blk a) : (b = 0 ∧ a = 8) ∨ (b = 1 ∧ a = 16) := by
  obtain ⟨hb, -, -, ha, h1, h2⟩ := h
  rw [hm] at hb
  by_cases h0 : b = 0
  · subst h0; simp [ambMem] at hb; subst hb; simp [ambBlk] at ha; exact Or.inl ⟨rfl, ha.symm⟩
  · by_cases h1' : b = 1
    · subst h1'; simp [ambMem] at hb; subst hb; simp [ambBlk] at ha; exact Or.inr ⟨rfl, ha.symm⟩
    · simp [ambMem, h0, h1'] at hb

/-- Casting 16, the end of `A` and the start of `B`, is ambiguous, with
the fresh identifier `ambNext`. -/
theorem amb_cast (m : Mem) (hm : m.blocks = ambMem.blocks) : Mem.IntToPtr m 16 (.amb 0 1 m.ambNext) :=
  .two (blk₁ := ambBlk 8) (blk₂ := ambBlk 16) (a₁ := 8) (a₂ := 16) (by decide)
    (by refine ⟨?_, rfl, rfl, rfl, by decide, by decide⟩; rw [hm]; rfl)
    (by refine ⟨?_, rfl, rfl, rfl, by decide, by decide⟩; rw [hm]; rfl) rfl rfl

/-- One live exposed object of size zero, block 0, revealed at 8. (Not a
well-formed memory, which has no live zero-size block, `Mem.WF.pos`: the
test checks the cast itself.) -/
def zeroBlk : Block :=
  { size := 0, contents := fun _ => .undef, alive := true, addr := some 8, exposed := true, born := 0,
    died := none }

def zeroMem : Mem := { blocks := fun b => if b = 0 then some zeroBlk else none, next := 1, clock := 1 }

/-- **The candidates of an ambiguous cast are distinct.** Casting 8, the
address of the one exposed zero-size object, which ends where it starts:
its only result is that object (`IntToPtr.one`), never an ambiguity of the
object with itself (twenty-first review: `IntToPtr.two` did not require
`b₁ ≠ b₂`, so `.amb 0 0` was a result too). -/
theorem zero_block_cast_one : Mem.IntToPtr zeroMem 8 (.blk 0 0) ∧
    ∀ p, Mem.IntToPtr zeroMem 8 p → p = .blk 0 0 := by
  have hcand : ∀ b blk a, Mem.Cand zeroMem (8 : BitVec 64).toNat b blk a → b = 0 ∧ blk = zeroBlk ∧ a = 8 := by
    rintro b blk a ⟨hb, -, -, ha, -, -⟩
    by_cases h0 : b = 0
    · subst h0; simp only [zeroMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp only [zeroBlk, Option.some.injEq] at ha; exact ⟨rfl, rfl, ha.symm⟩
    · simp [zeroMem, h0] at hb
  have hc0 : Mem.Cand zeroMem (8 : BitVec 64).toNat 0 zeroBlk 8 := ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
  refine ⟨.one hc0 fun b blk a h => (hcand b blk a h).1, fun p hp => ?_⟩
  cases hp with
  | none hn => exact absurd hc0 (hn _ _ _)
  | one hc _ => obtain ⟨rfl, rfl, rfl⟩ := hcand _ _ _ hc; rfl
  | two hne hc₁ hc₂ => exact absurd ((hcand _ _ _ hc₁).1.trans (hcand _ _ _ hc₂).1.symm) hne

/-- Locals holding two copies `p` and `q` of the ambiguous pointer of the
first cast (identifier 0): `q := p` copies the value, identifier included. -/
def env0 : Locals := fun _ => .undef

def ambEnv : Locals := fun x => if x = "p" ∨ x = "q" then .ptr (.amb 0 1 0) else .undef

/-- `ambMem` after the first cast (`bumpAmb`) and a dereference through `p`,
which picked `B` for identifier 0. -/
def ambPicked : Mem := ambMem.bumpAmb.commit (.amb 0 1 0) true

/-- The first cast, then `q := p`, give `ambEnv`. -/
theorem amb_cast_copy (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) :
    Step fm P genv (.run (.intToPtr "p" (.const 16)) k env0 stk ambMem) none
      (.run .skip k (env0.set "p" (.ptr (.amb 0 1 0))) stk ambMem.bumpAmb) ∧
    Step fm P genv (.run (.assign "q" (.var "p")) k ((env0.set "p" (.ptr (.amb 0 1 0))))
      stk ambMem.bumpAmb) none (.run .skip k ambEnv stk ambMem.bumpAmb) := by
  refine ⟨.intToPtr rfl (amb_cast ambMem rfl), ?_⟩
  have : ((env0.set "p" (.ptr (.amb 0 1 0))).set "q" (.ptr (.amb 0 1 0))) = ambEnv := by
    funext x; simp only [Locals.set, ambEnv, env0]; split <;> split <;> simp_all
  rw [← this]
  exact .assign rfl

/-- Dereferencing `p` reads `B`'s first byte and records the pick of `B`. -/
theorem amb_deref (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont) (stk : List Frame) :
    Step fm P genv (.run (.load "c" .u8 (.var "p")) k ambEnv stk ambMem.bumpAmb) none
      (.run .skip k (ambEnv.set "c" (.int 0)) stk ambPicked) :=
  .load rfl (.mk (b := 1) (off := 0) (blk := ambBlk 16) (.amb rfl rfl (by decide)) rfl
    (.int (bs := [.int 0]) (by decide) (.other (fun _ _ h => by cases h) .nil) rfl))

/-- After that, `q - 1` has no normal successor: the copy shares the pick,
so it is the start of `B`, and moving before it is undefined. -/
theorem amb_copy_sub_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) (e : Option Event) (s : State) :
    Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const (-1))) k ambEnv stk ambPicked) e s → s = .wrong := by
  intro h
  cases h with
  | memUB => rfl
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | ptrAdd hp hn hadd =>
    simp only [evalPtr, evalExpr, ambEnv] at hp; cases hp
    simp only [evalInt, evalExpr] at hn; cases hn
    have hnorm : ambPicked.norm (.amb 0 1 0) = .blk 1 0 := by
      simp [Mem.norm, ambPicked, Mem.commit, Mem.bumpAmb, ambMem]
    rw [hnorm] at hadd
    cases hadd with
    | blk _ _ h0 _ => exact absurd h0 (by decide)

/-- A second cast of 16, after the pick, is a fresh ambiguity (identifier
1), and subtracting one from it picks `A`: one before its end. -/
theorem amb_recast_sub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) :
    Step fm P genv (.run (.intToPtr "p2" (.const 16)) k ambEnv stk ambPicked) none
      (.run .skip k (ambEnv.set "p2" (.ptr (.amb 0 1 1))) stk ambPicked.bumpAmb) ∧
    Step fm P genv (.run (.ptrAdd "r" (.var "p2") (.const (-1))) k (ambEnv.set "p2" (.ptr (.amb 0 1 1))) stk
        ambPicked.bumpAmb) none
      (.run .skip k ((ambEnv.set "p2" (.ptr (.amb 0 1 1))).set "r" (.ptr (.blk 0 7))) stk
        (ambPicked.bumpAmb.commitAdd (.amb 0 1 1) (-1 : BitVec 64).toInt)) := by
  refine ⟨.intToPtr rfl (amb_cast ambPicked rfl), ?_⟩
  have hnorm : ambPicked.bumpAmb.norm (.amb 0 1 1) = .amb 0 1 1 := by
    simp [Mem.norm, ambPicked, Mem.commit, Mem.bumpAmb, ambMem, Mem.aliveB, ambBlk]
  have := Step.ptrAdd (fm := fm) (P := P) (genv := genv) (x := "r") (e₁ := .var "p2") (e₂ := .const (-1)) (k := k)
    (env := ambEnv.set "p2" (.ptr (.amb 0 1 1))) (stk := stk) (m := ambPicked.bumpAmb) (p := .amb 0 1 1)
    (n := -1) (p' := .blk 0 7) (by simp [evalPtr, evalExpr, Locals.set]) rfl
    (by rw [hnorm]; exact .ambDown (blk := ambBlk 8) rfl rfl (by decide) (by decide))
  exact this

/-! ### A stored ambiguous pointer keeps its identifier -/

/-- An 8-byte object `C` (block 2), holding nothing yet; its address does
not matter. -/
def holdBlk : Block :=
  { size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 2,
    died := none }

/-- `A` and `B` as in `ambMem`, and `C`, after the cast of 16 that gave
the ambiguous pointer with identifier 0 (so `ambNext = 1`). -/
def holdMem : Mem :=
  { blocks := fun b => if b = 0 then some (ambBlk 8) else if b = 1 then some (ambBlk 16)
      else if b = 2 then some holdBlk else none,
    next := 3, clock := 3, ambNext := 1 }

/-- Locals: `p` and `q` copies of the ambiguous pointer, `s` the address
of `C`. -/
def holdEnv : Locals := fun x =>
  if x = "p" ∨ x = "q" then .ptr (.amb 0 1 0) else if x = "s" then .ptr (.blk 2 0) else .undef

/-- The eight fragments of the ambiguous pointer. -/
def ambFrags : List AByte := (List.range 8).map (AByte.frag (.amb 0 1 0))

/-- `holdMem` after `*s = p`: `C` holds the pointer whole. -/
def heldMem : Mem := holdMem.update 2 (Mem.setBytes holdBlk 0 ambFrags)

/-- `heldMem` after a dereference through `q`, which picked `B`. -/
def heldPicked : Mem := heldMem.commit (.amb 0 1 0) true

/-- `*s = p` stores the eight fragments of `p` into `C`; storing a pointer
does not use it, so it picks nothing. -/
theorem held_store (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) :
    Step fm P genv (.run (.store .ptr (.var "s") (.var "p")) k holdEnv stk holdMem) none
      (.run .skip k holdEnv stk heldMem) :=
  .store (p := .blk 2 0) (v := .ptr (.amb 0 1 0)) rfl rfl
    (.mk (b := 2) (off := 0) (blk := holdBlk) (.blk rfl rfl (by decide) (by decide)) rfl rfl)

/-- Then dereferencing the copy `q` reads `B`'s first byte and picks `B`. -/
theorem held_deref (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) :
    Step fm P genv (.run (.load "c" .u8 (.var "q")) k holdEnv stk heldMem) none
      (.run .skip k (holdEnv.set "c" (.int 0)) stk heldPicked) :=
  .load rfl (.mk (b := 1) (off := 0) (blk := ambBlk 16) (.amb rfl rfl (by decide)) rfl
    (.int (bs := [.int 0]) (by decide) (.other (fun _ _ h => by cases h) .nil) rfl))

/-- Reloading the stored pointer whole (`Decode.ptrWhole`) gives it back,
identifier and all. -/
theorem held_reload (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) :
    Step fm P genv (.run (.load "r" .ptr (.var "s")) k holdEnv stk heldPicked) none
      (.run .skip k (holdEnv.set "r" (.ptr (.amb 0 1 0))) stk heldPicked) :=
  .load rfl (.mk (b := 2) (off := 0) (blk := Mem.setBytes holdBlk 0 ambFrags)
    (.blk rfl rfl (by decide) (by decide)) rfl (.ptrWhole (by decide)))

/-- **Every reload of the stored pointer shares the pick**: whatever a
load of `*s` returns, subtracting one from it has no normal successor. The
reloaded pointer is the start of `B` and cannot be moved into `A`; a load
that read a whole pointer as a fresh integer-to-pointer cast would allow
`A` (`one past A - 1`). -/
theorem held_reload_sub_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) (m' : Mem) (v : Val) (hl : Mem.Load heldPicked .ptr (.blk 2 0) m' v)
    (e : Option Event) (s : State) :
    Step fm P genv (.run (.ptrAdd "t" (.var "r") (.const (-1))) k (holdEnv.set "r" v) stk m') e s →
      s = .wrong := by
  obtain ⟨hres, hb, hdec⟩ := hl
  cases hres with
  | blk hb' _ _ _ =>
    have hblk : _ = Mem.setBytes holdBlk 0 ambFrags := Option.some.inj (hb.symm.trans (by rfl))
    subst hblk
    have hw : Mem.wholePtr (Mem.getBytes (Mem.setBytes holdBlk 0 ambFrags) 0 Mem.Chunk.ptr.size) =
        some (.amb 0 1 0) := by decide
    cases hdec with
    | ptrWhole h =>
      rw [hw] at h; cases h
      intro hs
      cases hs with
      | memUB => rfl
      | condUB hs => rcases hs with hs | hs <;> cases hs
      | ptrAdd hp hn hadd =>
        simp only [evalPtr, evalExpr, Locals.set] at hp; cases hp
        simp only [evalInt, evalExpr] at hn; cases hn
        have hnorm : (heldPicked.commit (.blk 2 0) true).norm (.amb 0 1 0) = .blk 1 0 := by
          simp [Mem.norm, heldPicked, heldMem, Mem.commit, Mem.update, holdMem]
        rw [hnorm] at hadd
        cases hadd with
        | blk _ _ h0 _ => exact absurd h0 (by decide)
    | ptrInts h => rw [hw] at h; cases h
    | int hc => exact absurd rfl hc
    | indet hc => exact absurd rfl hc
    | ptrIndet h => rw [hw] at h; cases h

/-! ### Returning the address of a local object -/

/-- Returning `x`, the address of the object of the enclosing `scope`, to
the environment: the address is converted while the object is alive, then
the object dies. -/
theorem ret_local_top (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) :
    ∃ m' i, Step fm P genv
      (.run (.ret (.var "x")) (.endScope 0 .stop) (fun _ => .ptr (.blk 0 0)) [] (Mem.empty.alloc 8).1) none
      (.ret (.int i) [] m') := by
  let m := (Mem.empty.alloc 8).1
  have hb : m.blocks 0 = some (liveBlk) := rfl
  have hc : Mem.Consistent m (fun _ => 8) := by
    refine ⟨fun b blk h => ?_, fun b b' blk blk' hne h h' _ _ => ?_, by simp [m, Mem.alloc, Mem.update, Mem.empty]⟩
    · by_cases h0 : b = 0
      · subst h0; rw [hb] at h; cases h; simp [blockAlign, liveBlk]
      · simp [m, Mem.alloc, Mem.update, Mem.empty, h0] at h
    · by_cases h0 : b = 0
      · have h0' : b' ≠ 0 := fun e => hne (h0.trans e.symm)
        simp [m, Mem.alloc, Mem.update, Mem.empty, h0'] at h'
      · simp [m, Mem.alloc, Mem.update, Mem.empty, h0] at h
  have hva : Mem.ValidAddr m 0 liveBlk 8 := by
    refine ⟨by decide, by decide, by decide, fun b' blk' a' hne h' _ _ => ?_, _, hc, rfl⟩
    have hne' : b' ≠ 0 := hne
    simp [m, Mem.alloc, Mem.update, Mem.empty, hne'] at h'
  exact ⟨_, _, .retTop rfl (by simp) (.ptr (p := .blk 0 0) (.blk hb (by decide)
    (.mk (blk := { liveBlk with addr := some 8 }) (.fresh hb rfl rfl hva) (by simp [Mem.update]))) .nil)⟩

/-! ### Indeterminate arguments and results -/

/-- A function that ignores its one parameter. -/
def ignoreProg : Prog := { funcs := [("f", { params := ["a"], body := .ret (.const 0) })], globals := [] }

/-- Passing an uninitialised variable to a function of the unit is
undefined, whatever the program and even if the callee ignores it: the
only step is to UB. -/
theorem call_undef_arg_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (k : Cont) (stk : List Frame) (m : Mem) (e : Option Event) (s : State) :
    Step fm P genv (.run (.call "r" "f" [.var "u"]) k (fun _ => .undef) stk m) e s → s = .wrong := by
  intro h
  cases h with
  | memUB => rfl
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | callUB => rfl
  | callArgUB => rfl
  | call _ hargs _ hdet =>
    simp only [List.mapM_cons, List.mapM_nil, evalExpr] at hargs
    cases hargs
    exact absurd trivial (hdet .undef (by simp))

/-- The UB step exists. -/
theorem call_undef_arg_ub (fm : FloatModel) (genv : String → Option BlockId) (m : Mem) :
    Step fm ignoreProg genv (.run (.call "r" "f" [.var "u"]) .stop (fun _ => .undef) [] m) none .wrong :=
  .callArgUB (vs := [.undef]) rfl ⟨_, List.mem_singleton_self _, trivial⟩

/-- With an integer argument, the same call is defined. -/
theorem call_int_arg_steps (fm : FloatModel) (genv : String → Option BlockId) (m : Mem) :
    ∃ s, s ≠ .wrong ∧
      Step fm ignoreProg genv (.run (.call "r" "f" [.const 3]) .stop (fun _ => .undef) [] m) none s := by
  refine ⟨_, ?_, .call rfl (vs := [.int 3]) rfl rfl (by simp [Val.Indet])⟩
  exact nofun

/-- Returning a partly indeterminate value to a caller in the unit is
undefined: the only step is to UB. -/
theorem ret_mixed_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (bs : List AByte) (k k' : Cont) (env' : Locals) (stk : List Frame) (m : Mem) (e : Option Event) (s : State) :
    Step fm P genv (.run (.ret (.var "u")) k (fun _ => .mixed bs) (.internal "r" k' env' :: stk) m) e s →
      s = .wrong := by
  intro h
  cases h with
  | memUB => rfl
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | retUB => rfl
  | retTopUB => rfl
  | retTop _ hni => exact absurd rfl (hni _ _ _ _)
  | ret hv _ hdet =>
    simp only [evalExpr] at hv
    cases hv
    exact absurd trivial hdet

/-- Copying an uninitialised variable is defined. -/
theorem copy_undef_defined (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (m : Mem) :
    Step fm P genv (.run (.assign "x" (.var "u")) .stop (fun _ => .undef) [] m) none
      (.run .skip .stop (Locals.set (fun _ => .undef) "x" .undef) [] m) :=
  .assign rfl

/-! ### Pointer conditions and zero-size objects (tenth review) -/

/-- One live unrevealed 8-byte object, block 0. -/
def oneObj : Mem := (Mem.empty.alloc 8).1

/-- The same object, dead. -/
def oneObjDead : Mem := oneObj.free 0 liveBlk

/-- `if (p)` with `p` a pointer to a live object takes the true branch, and
only it (C11 6.8.4.1p2: a pointer to an object is not null). -/
theorem ite_live_ptr_only_true (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (s₁ s₂ : Stmt) (k : Cont) (stk : List Frame) :
    Step fm P genv (.run (.ite (.var "p") s₁ s₂) k (fun _ => .ptr (.blk 0 0)) stk oneObj) none
        (.run s₁ k (fun _ => .ptr (.blk 0 0)) stk oneObj) ∧
      ∀ e s, Step fm P genv (.run (.ite (.var "p") s₁ s₂) k (fun _ => .ptr (.blk 0 0)) stk oneObj) e s →
        s = .run s₁ k (fun _ => .ptr (.blk 0 0)) stk oneObj := by
  refine ⟨.iteT rfl, fun e s h => ?_⟩
  cases h with
  | iteT => rfl
  | iteF h => cases h
  | condUB hs h => rcases hs with hs | hs <;> cases hs; cases h
  | memUB h => cases h

/-- `if (p)` with `p` null takes the false branch, and only it. -/
theorem ite_null_only_false (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (s₁ s₂ : Stmt) (k : Cont) (stk : List Frame) (m : Mem) :
    Step fm P genv (.run (.ite (.var "p") s₁ s₂) k (fun _ => .ptr (.addr 0)) stk m) none
        (.run s₂ k (fun _ => .ptr (.addr 0)) stk m) ∧
      ∀ e s, Step fm P genv (.run (.ite (.var "p") s₁ s₂) k (fun _ => .ptr (.addr 0)) stk m) e s →
        s = .run s₂ k (fun _ => .ptr (.addr 0)) stk m := by
  refine ⟨.iteF rfl, fun e s h => ?_⟩
  cases h with
  | iteT h => cases h
  | iteF => rfl
  | condUB hs h => rcases hs with hs | hs <;> cases hs; cases h
  | memUB h => cases h

/-- `while (p)` with `p` a pointer to an object whose lifetime has ended is
undefined (C11 6.2.4p2), as comparing it with null is: the only step is to
UB. -/
theorem loop_dangling_ptr_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (body : Stmt) (k : Cont) (stk : List Frame) :
    Step fm P genv (.run (.loop (.var "p") body) k (fun _ => .ptr (.blk 0 0)) stk oneObjDead) none .wrong ∧
      ∀ e s, Step fm P genv (.run (.loop (.var "p") body) k (fun _ => .ptr (.blk 0 0)) stk oneObjDead) e s →
        s = .wrong := by
  refine ⟨.condUB (s₁ := .skip) (s₂ := .skip) (.inr rfl) rfl, fun e s h => ?_⟩
  cases h with
  | loopT h => cases h
  | loopF h => cases h
  | condUB => rfl
  | memUB => rfl

/-- An object of size zero is undefined (C11 6.7.6.2p5): the UB step
exists, and it is the only step. -/
theorem scope_zero_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (x : Var)
    (body : Stmt) (k : Cont) (env : Locals) (stk : List Frame) (m : Mem) :
    Step fm P genv (.run (.scope x 0 body) k env stk m) none .wrong ∧
      ∀ e s, Step fm P genv (.run (.scope x 0 body) k env stk m) e s → s = .wrong := by
  refine ⟨.memUB (.inl rfl), fun e s h => ?_⟩
  cases h with
  | memUB => rfl
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | scope hn => exact absurd hn (Nat.lt_irrefl 0)

/-! ### Environment accesses do not resolve an ambiguity (twelfth review)

The environment is modelled by its accesses, which carry addresses only
(docs/design/MEMORY-SPIKE.md, *First use picks one*, *The environment's
uses*). Any access it makes to `B` is explained by an environment that cast
the integer it received to a pointer of its own (a fresh ambiguity), which
does not resolve the unit's; so the unit's copies stay unresolved, and the
unit's own first use picks. -/

/-- `ambMem` after the first cast, with `A` and `B` shared with the
environment (they are exposed, so every handoff shares them). -/
def ambSharedMem : Mem :=
  { blocks := fun b => if b = 0 then some { ambBlk 8 with shared := true }
      else if b = 1 then some { ambBlk 16 with shared := true } else none,
    next := 2, clock := 2, ambNext := 1 }

/-- `ambSharedMem` after the environment wrote 5 at address 16, the first
byte of `B`. -/
def ambEnvWrote : Mem :=
  ambSharedMem.update 1 (Mem.setBytes { ambBlk 16 with shared := true } 0 [.int 5])

/-- **An environment write to `B` picks nothing.** An external call in
progress (holding the copies `p` and `q`) returns with a response that
writes address 16, the start of `B`; afterwards `q - 1` is defined and is
the last byte of `A`. A rule by which environment accesses resolve
ambiguities would leave this step only the UB successor. -/
theorem env_write_upper_keeps_amb (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (stk : List Frame) (v : BitVec 64) :
    Step fm P genv (.wait (.pending "r0" k ambEnv :: stk) ambSharedMem) (some (.extRet v [.write 16 5]))
      (.run .skip k (ambEnv.set "r0" (.int v)) stk ambEnvWrote) ∧
    Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const (-1))) k (ambEnv.set "r0" (.int v)) stk ambEnvWrote)
      none (.run .skip k ((ambEnv.set "r0" (.int v)).set "r" (.ptr (.blk 0 7))) stk
        (ambEnvWrote.commitAdd (.amb 0 1 0) (-1 : BitVec 64).toInt)) := by
  refine ⟨.extRet (.write (b := 1) (blk := { ambBlk 16 with shared := true }) (base := 16)
    ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ .nil), ?_⟩
  have hnorm : ambEnvWrote.norm (.amb 0 1 0) = .amb 0 1 0 := by
    simp [Mem.norm, ambEnvWrote, ambSharedMem, Mem.update, Mem.aliveB, Mem.setBytes, ambBlk]
  exact .ptrAdd (p := .amb 0 1 0) (n := -1) (by simp [evalPtr, evalExpr, Locals.set, ambEnv]) rfl
    (by rw [hnorm]; exact .ambDown (blk := { ambBlk 8 with shared := true }) rfl rfl (by decide) (by decide))

/-! ### Pointer-typed loads expose nothing (twentieth review)

A pointer-typed load of bytes that are not one pointer's fragments in
order resolves them to their integer value without exposing the blocks of
the fragments (`Mem.RevealFrags`); the integer-to-pointer conversion then
finds only blocks exposed before the load. Exposure happens when the
representation bytes are read as integers (a character read) or by a
pointer-to-integer cast. -/

/-- `X` (block 0): a live 8-byte object at `0x1000`, revealed but not
exposed. -/
def ovX : Block :=
  { size := 8, contents := fun _ => .int 0, alive := true, addr := some 0x1000, exposed := false, born := 0,
    died := none }

/-- `S` (block 1): an 8-byte object holding `&X` whole. -/
def ovS : Block :=
  { size := 8, contents := fun i => .frag (.blk 0 0) i, alive := true, addr := none, exposed := false,
    born := 1, died := none }

/-- `D` (block 2): an 8-byte object, the destination of the copy. -/
def ovD : Block :=
  { size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 2,
    died := none }

/-- Nothing is exposed. -/
def ovMem : Mem :=
  { blocks := fun b => if b = 0 then some ovX else if b = 1 then some ovS else if b = 2 then some ovD else none,
    next := 3, clock := 3 }

/-- **Overwriting part of a pointer does not expose its object.** Storing
the byte 4 over byte 0 of `S` (no read of the representation), then
reloading `S` as a pointer, gives a pointer through which no access is
defined: its address `0x1004` is inside `X`, but `X` was not exposed
before the load, and the load exposes nothing, so the integer-to-pointer
conversion finds no object (empty provenance). A load that exposed the
fragments it reads would give `&X[4]`. -/
theorem overwrite_reload_no_access (m₁ m₂ : Mem) (v : Val)
    (hs : Mem.Store ovMem .u8 (.blk 1 0) (.int 4) m₁) (hl : Mem.Load m₁ .ptr (.blk 1 0) m₂ v)
    (p : Ptr) (hp : v = .ptr p) (c : Mem.Chunk) (m₃ : Mem) (w : Val) : ¬ Mem.Load m₂ c p m₃ w := by
  -- No block is exposed, and revealing addresses keeps it so.
  let NoExp (m : Mem) : Prop := ∀ b blk, m.blocks b = some blk → blk.exposed = false
  have hP : ∀ {m q m'}, Mem.RevealPtr m q m' → NoExp m → NoExp m' := by
    intro m q m' h hn
    cases h
    all_goals first
      | exact hn
      | (rename_i hR; intro b' blk' hb'; cases hR
         all_goals first
           | exact hn _ _ hb'
           | (simp only [Mem.update] at hb'; split at hb'
              · cases hb'; have := hn _ _ (by assumption); exact this
              · exact hn _ _ hb'))
  have hF : ∀ {m bs m'}, Mem.RevealFrags m bs m' → NoExp m → NoExp m' := by
    intro m bs m' h
    induction h with
    | nil => exact id
    | fragLive _ hq _ ih => exact fun hn => ih (hP hq hn)
    | fragDead _ _ ih => exact ih
    | other _ _ ih => exact ih
  cases hs with
  | mk hR hb he =>
  cases hR with
  | blk hb₀ _ _ _ =>
  simp only [Mem.encode] at he; cases he
  have hb₁ := hb.symm.trans hb₀; cases hb₁
  have hS : ovMem.blocks 1 = some ovS := rfl
  rw [hS] at hb₀; cases hb₀
  have hn₁ : NoExp ((ovMem.commit (.blk 1 0) true).update 1 (Mem.setBytes ovS 0 [.int (BitVec.truncate 8 (4 : BitVec 64))])) := by
    intro b blk h
    simp only [Mem.update, Mem.commit, ovMem] at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      first | (cases h; rfl) | cases h
  cases hl with
  | mk hR' hb' hd =>
  cases hR' with
  | blk hb₂ _ _ _ =>
  have hb₃ := hb'.symm.trans hb₂; cases hb₃
  simp only [Mem.update, Mem.commit, ↓reduceIte] at hb₂; cases hb₂
  cases hd with
  | ptrWhole h =>
    have h' : Mem.wholePtr (Mem.getBytes (Mem.setBytes ovS 0 [.int (BitVec.truncate 8 (4 : BitVec 64))]) 0
        Mem.Chunk.ptr.size) = none := by decide
    rw [h'] at h; cases h
  | ptrInts _ hr _ hi =>
    have hn := hF hr (by simpa [Mem.commit] using hn₁)
    cases hi with
    | none =>
      cases hp
      intro hL
      cases hL with
      | mk hR _ _ => simp only [Mem.norm] at hR; cases hR
    | one hc => exact absurd (hn _ _ hc.1) (by simp [hc.2.2.1])
    | two _ hc => exact absurd (hn _ _ hc.1) (by simp [hc.2.2.1])
  | int hc => exact absurd rfl hc
  | indet hc => exact absurd rfl hc
  | ptrIndet => cases hp

/-- `i` character copies from `S` to `D`, from byte `i` on: `D[j] = S[j]`
through an `unsigned char` read and write. -/
inductive CharCopy : Nat → Mem → Mem → Prop
  | done {m} : CharCopy 8 m m
  | step {i m m₁ m₂ m₃ v} : Mem.Load m .u8 (.blk 1 i) m₁ v → Mem.Store m₁ .u8 (.blk 2 i) v m₂ →
      CharCopy (i + 1) m₂ m₃ → CharCopy i m m₃

/-- **A byte-wise copy through character reads does expose.** Copying
`S` into `D` byte by byte through `unsigned char` reads and writes, then
reloading `D` as a pointer, gives `&X`, through which `X` can be read:
the character reads of `&X`'s representation exposed `X` before the
pointer-typed load (the contrast with `overwrite_reload_no_access`). -/
theorem bytecopy_reload_access :
    ∃ m m' m'' w, CharCopy 0 ovMem m ∧ Mem.Load m .ptr (.blk 2 0) m' (.ptr (.blk 0 0)) ∧
      Mem.Load m' .i64 (.blk 0 0) m'' w := by
  have hc : CharCopy 0 ovMem _ :=
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    (.step (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))
      (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)
    .done))))))))
  exact ⟨_, _, _, _, hc, .mk (.blk rfl rfl (by decide) (by decide)) rfl (.ptrInts (by decide)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
        (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
          (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))))))) rfl
      (.one (b := 0) (a := 0x1000) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ fun b' blk' a' hc => by
        obtain ⟨hb, -, he, -⟩ := hc
        by_cases h0 : b' = 0
        · exact h0
        · exfalso
          simp [Mem.update, Mem.commit, Mem.setBytes, ovMem, h0] at hb
          split at hb <;> (try split at hb) <;> (try split at hb) <;>
            first | (cases hb; simp [ovS, ovD] at he; done) | cases hb)),
    .mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
        (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
          (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))))))) rfl)⟩

/-! ### Environment events need their prerequisites (twenty-fourth review) -/

/-- Address 100 is not shared memory of `oneByte`. -/
theorem oneByte_bad100 : Mem.EnvBadAccess oneByte [.read 100 0] :=
  .readBad fun b blk base h => by
    obtain ⟨hb, -, -, ha, h1, h2⟩ := h
    by_cases h0 : b = 0
    · subst h0; simp [oneByte] at hb; subst hb
      simp only [oneByteBlk, Option.some.injEq] at ha h1 h2; omega
    · simp [oneByte, h0] at hb

/-- The same response to a pending external call is a contract
violation. -/
theorem pending_extRet_bad (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (x : Var) (k : Cont) (env : Locals) (v : BitVec 64) :
    Step fm P genv (.wait [.pending x k env] oneByte) (some (.extRet v [.read 100 0])) .envWrong :=
  .envBad ⟨⟨_, _, _, _, rfl⟩, oneByte_bad100⟩

/-- **An unsolicited return has no step.** From the quiescent state (no
external call pending) a return whose read is outside shared memory is not
a contract violation (it is one in response to a pending call,
`pending_extRet_bad`), as a return without accesses has no step either
(`Step.extRet` needs a pending call). -/
theorem unsolicited_extRet_no_step (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (v : BitVec 64) (s : State) :
    ¬ Step fm P genv (.wait [] oneByte) (some (.extRet v [.read 100 0])) s := by
  intro h
  cases h with
  | envBad hv =>
    -- what the violation asserts of the empty call stack
    revert hv
    simp [EnvViolation]

/-- The unit is inside an internal call. -/
theorem internal_head (x : Var) (k : Cont) (env : Locals) :
    (∀ x' k' env' stk', [Frame.internal x k env] ≠ .internal x' k' env' :: stk') ↔ False :=
  ⟨fun h => h _ _ _ _ rfl, False.elim⟩

/-- **A call in from inside an internal call has no step**, even when its
read is outside shared memory (`Step.callIn` needs the unit not to be in
an internal call). -/
theorem callIn_internal_no_step (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)
    (x : Var) (k : Cont) (env : Locals) (f : String) (args : List (BitVec 64)) (s : State) :
    ¬ Step fm P genv (.wait [.internal x k env] oneByte) (some (.callIn f args [.read 100 0])) s := by
  intro h
  cases h with
  | callIn hni => exact hni _ _ _ _ rfl
  | envBad hv =>
    -- what the violation asserts of the internal call
    revert hv
    simp only [EnvViolation, internal_head, false_and, imp_self]

end VerifiedCC.Spike.SemTests
