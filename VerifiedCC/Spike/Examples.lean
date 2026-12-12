/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Proof
import VerifiedCC.Spike.ConstPropProof

/-!
# Regression examples for the spike

Concrete programs with executions checked step by step (each `Star` is
built from the step rules, not computed), for the behaviours PLAN.md asks
the spike to exercise (*The memory bridge*), so that a semantics that lost
one of them would break here:

* returning an exposed `uintptr_t` (`exposed_spike`, `exposed_flat`: the
  same trace on both memory models);
* returning the address of a local object to the environment
  (`dangling_return_spike`: not UB, and the dead object is not shared);
* an environment write to an address guessed from one byte of a pointer is
  both accepted and a violation (`guess_write_ok`, `guess_write_bad`);
* copying a pointer through bytes and dereferencing the copy
  (`bytecopy_spike`);
* reusing a dead stack slot: two objects of a `scope` in a loop get the same
  address (`reuse_spike`, `reuse_flat`);
* a callback during an external call (`callback_spike`, `callback_flat`);
* NaN bits: an operation with two permitted NaN results with distinct
  nonzero payloads (`nan_payloads`), both reachable, and constant
  propagation's folded result among them (`nan_spike_a`, `nan_spike_b`,
  `nan_folded`, `nan_flat_b`);
* pointer equality: one past the end of an unrevealed 1-byte object never
  compares equal to the start of another (`not_mayAlias_one_byte`); an
  unspecified comparison is recorded, and repeating it gives the same
  result (`ptrEq_repeats`); a real comparison step from two unrevealed
  objects records its outcome, and a later revelation must agree with it
  (`ptrEq_step_true`, `no_reveal_B_inconsistent`, `reveal_B_consistent`,
  `reveal_B_without_eq`);
* exposure is sharing at the next transfer of control: an object whose
  address the unit cast to an integer may be read by the environment once
  it has control, whatever crosses the boundary (`exposed_shared_at_call`),
  including a tagged integer `addr | 7` (`tagged_int_escape`);
* environment accesses are taken in order: a read sees the response's
  earlier writes (`read_after_write`, `no_read_before_write`); a read
  outside shared memory
  after a matching read is a violation (`envBad_after_match`), after a
  read that disagrees with the source's byte it is no step at all
  (`no_step_after_mismatch`);
* an unresolved ambiguous pointer `amb A B i` whose `B` dies before its
  first use is one past the end of `A`, consistently for every use
  (`amb_norm_dead` to `amb_no_load`); passed to the environment while
  unresolved, it lets the environment reach both candidates
  (`amb_escape_both`);
* sharing through memory needs a pointer stored whole: a lone fragment
  shares nothing (`lone_fragment_private`, `whole_pointer_reaches`), nor
  does an integer designate an unexposed block (`int_root_unexposed`);
* the environment's reads of a fragment of an unrevealed pointer choose
  its address, consistently for the rest of the response: two reads of
  the same byte that see 0 then 1 are rejected, and cannot excuse a later
  violation (`lone_frag_reads_inconsistent`, `lone_frag_reads_not_envBad`),
  nor can a read that sees a byte no aligned address has
  (`lone_frag_read_misaligned`), while two reads that agree are accepted
  (`lone_frag_reads_consistent`);
* a word-wise copy (64-bit load and store) of a partly uninitialised word
  keeps its initialised byte (`word_copy_keeps_byte`);
* an object too large to place is UB at its allocation
  (`scope_too_large`, `scope_largest_fits`).
-/

set_option linter.unusedSimpArgs false

namespace VerifiedCC.Spike.Examples

open VerifiedCC.Sem VerifiedCC.Spike.Flat

/-! ### Helpers -/

theorem Star.silent {σ ε : Type} {L : LTS σ ε} {s s' s'' : σ} {tr : List ε} (h : L.step s none s')
    (h' : Star L s' tr s'') : Star L s tr s'' := Star.step h h'

theorem Star.event {σ ε : Type} {L : LTS σ ε} {s s' s'' : σ} {e : ε} {tr : List ε}
    (h : L.step s (some e) s') (h' : Star L s' tr s'') : Star L s (e :: tr) s'' := Star.step h h'

/-- An address is valid for `b` if no other block is revealed and some
consistent placement puts `b` there. -/
theorem validAddr_of {m : Mem} {b : BlockId} {blk : Block} {a : Nat}
    (h : ∀ b' blk', b' ≠ b → m.blocks b' = some blk' → blk'.addr = none)
    (h8 : a % 8 = 0) (hp : 0 < a) (hw : a + blk.size < 2 ^ 64) (pl : BlockId → Nat)
    (hpl : Mem.Consistent m pl) (hpb : pl b = a) : Mem.ValidAddr m b blk a :=
  ⟨h8, hp, hw, fun b' blk' a' hne hb ha _ => (by rw [h b' blk' hne hb] at ha; cases ha), pl, hpl, hpb⟩

/-- A placement of the blocks of a memory with no recorded comparisons. -/
theorem consistent_of {m : Mem} {pl : BlockId → Nat} (hc : m.constraints = [])
    (hblk : ∀ b blk, m.blocks b = some blk → pl b % blockAlign = 0 ∧ 0 < pl b ∧ pl b + blk.size < 2 ^ 64 ∧
      ∀ a, blk.addr = some a → pl b = a)
    (hdis : ∀ b b' blk blk', b ≠ b' → m.blocks b = some blk → m.blocks b' = some blk' →
      Mem.lifetimesOverlap blk blk' → Mem.lifetimesOverlap blk' blk →
      pl b + blk.size ≤ pl b' ∨ pl b' + blk'.size ≤ pl b) : Mem.Consistent m pl :=
  ⟨hblk, hdis, by rw [hc]; simp⟩

/-- Discharges the conditions of `consistent_of` for the small concrete
memories of the examples (blocks `0` and `1`). -/
local macro "place" : tactic => `(tactic| first
  | (intro b blk hb
     by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> (try subst h0) <;> (try subst h1) <;>
       simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes,
         Mem.bumpAmb, Mem.observe, freeAll, Cont.scopes, *] at hb <;> subst_vars <;> simp [VerifiedCC.Spike.blockAlign])
  | (intro b b' blk blk' hne hb hb' ho ho'
     by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> by_cases h0' : b' = 0 <;> by_cases h1' : b' = 1 <;>
       (try subst h0) <;> (try subst h1) <;> (try subst h0') <;> (try subst h1') <;>
       simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes,
         Mem.bumpAmb, Mem.observe, freeAll, Cont.scopes, *] at hb hb' hne <;> subst_vars <;>
       simp_all [Mem.lifetimesOverlap]))

/-- The exposure closure has nothing to do when no root is a pointer and no
block is alive. -/
theorem closure_dead {m : Mem} {roots : List Val}
    (h : ∀ b blk, m.blocks b = some blk → blk.alive = false) : Mem.ExposeClosure roots m m := by
  refine .done fun b blk hre _ => ?_
  obtain ⟨blk', hb', hal⟩ := hre.1
  rw [h b blk' hb'] at hal; cases hal

/-- The exposure closure has nothing to do in an empty memory. -/
theorem closure_empty {roots : List Val} : Mem.ExposeClosure roots Mem.empty Mem.empty :=
  closure_dead fun _ _ h => by cases h

/-- The initial flat memory of the examples: a stack `[0x1000, 0x2000)`. -/
def stk0 : FMem := fun a => if 4096 ≤ a ∧ a < 8192 then some 0 else none

/-- The flat layout of the examples: no globals, 16 bytes of frame overhead. -/
def lay : Layout := { stackLo := 4096, globalAddr := fun _ => none, overhead := fun _ => 16 }

theorem envMem_refl (lo sp : Nat) (f : FMem) : EnvMem lo sp f f := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### Returning an exposed `uintptr_t` -/

/-- `uintptr_t main(void) { char x[8]; return (uintptr_t)&x; }` -/
def exposedMain : Func :=
  { params := [], body := .scope "x" 8 (.seq (.ptrToInt "y" (.var "x")) (.ret (.var "y"))), exported := true }

def exposedProg : Prog := { funcs := [("main", exposedMain)], globals := [] }

/-- The source may reveal the object at `0x1FE8`, the address the flat
machine gives it below a frame at `0x2000`; the integer returned to the
environment is that address. -/
theorem exposed_spike (fm : FloatModel) : ∃ m, Star (lts fm exposedProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut 0x1FE8] (.wait [] m) := by
  apply Exists.intro
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent (.scope (by decide) (by exact ⟨fun _ => 0x1FE8, consistent_of rfl (by place) (by place)⟩)) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.ptrToInt (p := .blk 0 0) rfl ⟨_, rfl, rfl⟩
    (.blk (a := 0x1FE8) rfl (by decide) (.mk (.fresh rfl rfl rfl (validAddr_of (fun b' blk' hne hb => by
      have hne' : b' ≠ 0 := hne; simp [Mem.alloc, Mem.update, Mem.empty, hne'] at hb) (by decide) (by decide) (by decide)
      (fun _ => 0x1FE8) (consistent_of rfl (by place) (by place)) rfl)) rfl))) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  refine Star.event (.retOut (by simp) (.int .nil) (closure_dead fun b blk hb => ?_)) (.refl _)
  by_cases h : b = 0
  · subst h; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty] at hb; rw [← hb]
  · simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, h] at hb

/-- The flat machine: the environment calls in at stack pointer `0x2000`,
the frame overhead takes 16 bytes, the object gets the next 8. -/
theorem exposed_flat (fm : FloatModel) : Star (Flat.lts fm exposedProg lay) (.wait [] stk0 8192)
    [.callIn "main" [] [], .retOut 0x1FE8] (.wait [] stk0 8192) := by
  refine Star.event (.callIn (sp' := 8192) (by simp) rfl rfl rfl (by simp [EnvTouches, StackReserved])
    (envMem_refl _ _ _) .nil ⟨by decide, by decide, by decide⟩ (by decide)) ?_
  refine Star.silent (.scope (by decide) (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent .ptrToInt ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.ret (Bridge.FrameMem.refl _ _ _)) ?_
  exact Star.event (.retOut (by simp)) (.refl _)

/-! ### Returning the address of a local object -/

/-- `char *main(void) { char x[8]; return x; }` -/
def danglingMain : Func := { params := [], body := .scope "x" 8 (.ret (.var "x")), exported := true }

def danglingProg : Prog := { funcs := [("main", danglingMain)], globals := [] }

/-- Returning the address of a local object to the environment is not UB:
the address is converted while the object is alive (`Step.retTop`), the
object dies, and the `retOut` event carries the address (the environment
may discard it). The sharing closure comes after the unwinding, so the
dead object is not shared. -/
theorem dangling_return_spike (fm : FloatModel) : ∃ m, Star (lts fm danglingProg fun _ => none)
    (.wait [] Mem.empty) [.callIn "main" [] [], .retOut 0x1FE8] (.wait [] m) ∧
    ∀ b blk, m.blocks b = some blk → blk.alive = false ∧ blk.shared = false := by
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
    refine Star.silent (.scope (by decide) (by exact ⟨fun _ => 0x1FE8, consistent_of rfl (by place) (by place)⟩)) ?_
    refine Star.silent (.retTop rfl (by simp) (.ptr (p := .blk 0 0)
      (.blk (a := 0x1FE8) rfl (by decide) (.mk (.fresh rfl rfl rfl (validAddr_of (fun b' blk' hne hb => by
        have hne' : b' ≠ 0 := hne; simp [Mem.alloc, Mem.update, Mem.empty, hne'] at hb) (by decide) (by decide)
        (by decide) (fun _ => 0x1FE8) (consistent_of rfl (by place) (by place)) rfl)) rfl)) .nil)) ?_
    refine Star.event (.retOut (by simp) (.int .nil) (closure_dead fun b blk hb => ?_)) (.refl _)
    by_cases h : b = 0
    · subst h; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty] at hb; rw [← hb]
    · simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, h] at hb
  · intro b blk hb
    by_cases h : b = 0
    · subst h; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty] at hb; rw [← hb]
      exact ⟨rfl, rfl⟩
    · simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, h] at hb

/-! ### NaN bits -/

/-- Two quiet NaNs that differ in sign and in their (nonzero) payloads, so
a regression that cleared or canonicalised payload bits while keeping the
sign and quiet bit would change the result. -/
def nanA : BitVec 64 := 0x7FF800000000ABCD
def nanB : BitVec 64 := 0xFFF8000000001234

/-- The payload: the 51 fraction bits below the quiet bit. -/
def nanPayload (x : BitVec 64) : BitVec 51 := x.extractLsb' 0 51

/-- Both are quiet NaNs (exponent all ones, quiet bit set) of opposite
signs, with nonzero and distinct payloads. -/
theorem nan_payloads : nanA.extractLsb' 51 12 = 0xFFF ∧ nanB.extractLsb' 51 12 = 0xFFF ∧
    nanA.msb = false ∧ nanB.msb = true ∧
    nanPayload nanA = 0xABCD ∧ nanPayload nanB = 0x1234 := by decide

/-- A toy floating-point model in which `0 / 0` may yield either NaN
(constant folding picks `nanA`). The other results do not matter here.

This model admits the fixture payloads by definition. Whether
`lean-x86-float`'s C view permits `nanA` for `0.0 / 0.0` is not checked yet:
that check is blocked on the C view (kim-em/lean-x86-float#6); see
docs/design/MEMORY-SPIKE.md. -/
def nanFM : FloatModel where
  Permitted op a b r := r = (if op = .div ∧ a = 0 ∧ b = 0 then nanA else a + b) ∨
    (op = .div ∧ a = 0 ∧ b = 0 ∧ r = nanB)
  eval op a b := if op = .div ∧ a = 0 ∧ b = 0 then nanA else a + b
  eval_permitted _ _ _ := Or.inl rfl

/-- `double main(void) { double x = 0.0 / 0.0; return x; }` (bit patterns as integers). -/
def nanMain : Func :=
  { params := [], body := .seq (.fop "x" .div (.const 0) (.const 0)) (.ret (.var "x")), exported := true }

def nanProg : Prog := { funcs := [("main", nanMain)], globals := [] }

theorem nan_spike (r : BitVec 64) (hr : nanFM.Permitted .div 0 0 r) :
    Star (lts nanFM nanProg fun _ => none) (.wait [] Mem.empty)
      [.callIn "main" [] [], .retOut r] (.wait [] Mem.empty) := by
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.fop rfl rfl hr) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  exact Star.event (.retOut (by simp) (.int .nil) (closure_empty)) (.refl _)

/-- Both NaNs are reachable in the source. -/
theorem nan_spike_a : Star (lts nanFM nanProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut nanA] (.wait [] Mem.empty) := nan_spike _ (Or.inl (by decide))

theorem nan_spike_b : Star (lts nanFM nanProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut nanB] (.wait [] Mem.empty) :=
  nan_spike _ (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- Constant propagation folds the operation to `nanA`, one of the
source's results. -/
theorem nan_folded : Star (lts nanFM (ConstProp.transfProg nanFM nanProg) fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut nanA] (.wait [] Mem.empty) := by
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  exact Star.event (.retOut (by simp) (.int .nil) (closure_empty)) (.refl _)

/-- The flat machine may produce the other NaN too. -/
theorem nan_flat_b : Star (Flat.lts nanFM nanProg lay) (.wait [] stk0 8192)
    [.callIn "main" [] [], .retOut nanB] (.wait [] stk0 8192) := by
  refine Star.event (.callIn (sp' := 8192) (by simp) rfl rfl rfl (by simp [EnvTouches, StackReserved])
    (envMem_refl _ _ _) .nil ⟨by decide, by decide, by decide⟩ (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.fop (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.ret (Bridge.FrameMem.refl _ _ _)) ?_
  exact Star.event (.retOut (by simp)) (.refl _)

/-! ### A callback during an external call -/

/-- `long main(void) { long x = f(); return x; }`, with `f` external. -/
def cbMain : Func := { params := [], body := .seq (.ext "x" "f" []) (.ret (.var "x")), exported := true }

/-- `long cb(void) { return 5; }`, exported. -/
def cbCallee : Func := { params := [], body := .ret (.const 5), exported := true }

def cbProg : Prog := { funcs := [("main", cbMain), ("cb", cbCallee)], globals := [] }

/-- The environment calls `main`, which calls `f`; while `f` runs, the
environment calls `cb` back, which returns 5; then `f` returns 7. -/
theorem callback_spike (fm : FloatModel) : Star (lts fm cbProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .extCall "f" [], .callIn "cb" [] [], .retOut 5, .extRet 7 [], .retOut 7]
    (.wait [] Mem.empty) := by
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent .seq ?_
  refine Star.event (.ext rfl .nil (closure_empty)) ?_
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  refine Star.event (.retOut (by simp) (.int .nil) (closure_empty)) ?_
  refine Star.event (.extRet .nil) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  exact Star.event (.retOut (by simp) (.int .nil) (closure_empty)) (.refl _)

/-- The same on the flat machine: the callback comes in below the pending
call's pad and return address (`0x1FF0 - 16`). -/
theorem callback_flat (fm : FloatModel) : Star (Flat.lts fm cbProg lay) (.wait [] stk0 8192)
    [.callIn "main" [] [], .extCall "f" [], .callIn "cb" [] [], .retOut 5, .extRet 7 [], .retOut 7]
    (.wait [] stk0 8192) := by
  refine Star.event (.callIn (sp' := 8192) (by simp) rfl rfl rfl (by simp [EnvTouches, StackReserved])
    (envMem_refl _ _ _) .nil ⟨by decide, by decide, by decide⟩ (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.event .ext ?_
  refine Star.event (.callIn (sp' := 8160) (by simp) rfl rfl rfl (by simp [EnvTouches])
    (envMem_refl _ _ _) .nil ⟨by decide, by decide, by decide⟩ (by decide)) ?_
  refine Star.silent (.ret (Bridge.FrameMem.refl _ _ _)) ?_
  refine Star.event (.retOut (by simp)) ?_
  refine Star.event (.extRet (by simp [EnvTouches]) (envMem_refl _ _ _) .nil) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.ret (Bridge.FrameMem.refl _ _ _)) ?_
  exact Star.event (.retOut (by simp)) (.refl _)

/-! ### Reusing a dead stack slot -/

/-- `long main(void) { long s = 0; for (long i = 0; i < 2; i++) { char x[8]; s ^= (uintptr_t)&x; } return s; }` -/
def reuseBody : Stmt :=
  .seq (.assign "i" (.const 0)) (.seq (.assign "s" (.const 0)) (.seq
    (.loop (.binop .ltu (.var "i") (.const 2))
      (.seq (.scope "x" 8 (.seq (.ptrToInt "y" (.var "x")) (.assign "s" (.binop .xor (.var "s") (.var "y")))))
        (.assign "i" (.binop .add (.var "i") (.const 1)))))
    (.ret (.var "s"))))

def reuseMain : Func := { params := [], body := reuseBody, exported := true }

def reuseProg : Prog := { funcs := [("main", reuseMain)], globals := [] }

/-- The two objects (blocks 0 and 1) both get address `0x1FE8`: their
lifetimes do not overlap. So `s` is 0. -/
theorem reuse_spike (fm : FloatModel) : ∃ m, Star (lts fm reuseProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut 0] (.wait [] m) := by
  apply Exists.intro
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .seq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .seq ?_
  -- First iteration: block 0.
  refine Star.silent (.loopT rfl) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.scope (by decide) (by exact ⟨fun _ => 0x1FE8, consistent_of rfl (by place) (by place)⟩)) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.ptrToInt rfl ⟨_, rfl, rfl⟩
    (.blk (a := 0x1FE8) rfl (by decide) (.mk (.fresh rfl rfl rfl (validAddr_of (fun b' blk' hne hb => by
      have hne' : b' ≠ 0 := hne; simp [Mem.alloc, Mem.update, Mem.empty, hne'] at hb) (by decide) (by decide) (by decide)
      (fun _ => 0x1FE8) (consistent_of rfl (by place) (by place)) rfl)) rfl))) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipEnd ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipLoop ?_
  -- Second iteration: block 1, revealed at the same address.
  refine Star.silent (.loopT rfl) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.scope (by decide) (by exact ⟨fun _ => 0x1FE8, consistent_of rfl (by place) (by place)⟩)) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.ptrToInt rfl ⟨_, rfl, rfl⟩
    (.blk (a := 0x1FE8) rfl (by decide) (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide,
      fun b' blk' a' hne hb _ hov => ?_, fun _ => 0x1FE8, consistent_of rfl (by place) (by place), rfl⟩) rfl))) ?_
  · -- Block 0 died before block 1 was born.
    by_cases h0 : b' = 0
    · subst h0
      simp [freeAll, Mem.free, Mem.update, Mem.alloc, Mem.empty] at hb
      subst hb
      simp [Mem.lifetimesOverlap, Mem.alloc, Mem.update, freeAll, Mem.free, Mem.empty] at hov
    · have h1 : b' ≠ 1 := hne
      simp [freeAll, Mem.free, Mem.update, Mem.alloc, Mem.empty, h0, h1] at hb
  refine Star.silent .skipSeq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipEnd ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.assign rfl) ?_
  refine Star.silent .skipLoop ?_
  refine Star.silent (.loopF rfl) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  refine Star.event (.retOut (by simp) (.int .nil) (closure_dead fun b blk hb => ?_)) (.refl _)
  by_cases h0 : b = 0
  · subst h0; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty] at hb; rw [← hb]
  by_cases h1 : b = 1
  · subst h1; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty] at hb; rw [← hb]
  · simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, h0, h1] at hb

/-- The flat machine puts both objects at `0x1FE8`. -/
theorem reuse_flat (fm : FloatModel) : Star (Flat.lts fm reuseProg lay) (.wait [] stk0 8192)
    [.callIn "main" [] [], .retOut 0] (.wait [] stk0 8192) := by
  refine Star.event (.callIn (sp' := 8192) (by simp) rfl rfl rfl (by simp [EnvTouches, StackReserved])
    (envMem_refl _ _ _) .nil ⟨by decide, by decide, by decide⟩ (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent .assign ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .seq ?_
  refine Star.silent .assign ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .seq ?_
  refine Star.silent (.loopT (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.scope (by decide) (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent .ptrToInt ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .assign ?_
  refine Star.silent .skipEnd ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .assign ?_
  refine Star.silent .skipLoop ?_
  refine Star.silent (.loopT (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent (.scope (by decide) (by decide)) ?_
  refine Star.silent .seq ?_
  refine Star.silent .ptrToInt ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .assign ?_
  refine Star.silent .skipEnd ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent .assign ?_
  refine Star.silent .skipLoop ?_
  refine Star.silent (.loopF (by decide)) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.ret (Bridge.FrameMem.refl _ _ _)) ?_
  exact Star.event (.retOut (by simp)) (.refl _)

/-! ### Copying a pointer through bytes -/

/-- `AByte` is a pointer fragment. -/
def isFrag : AByte → Bool
  | .frag .. => true
  | _ => false

/-- Bytes with no pointer fragment are exposed as they are. -/
theorem exposeFrags_noFrag {m : Mem} : ∀ {bs : List AByte}, bs.all (fun x => !isFrag x) = true →
    Mem.ExposeFrags m bs m
  | [], _ => .nil
  | x :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .other (fun p i hx => by subst hx; simp [isFrag] at h) (exposeFrags_noFrag h.2)

/-- Bytes with no pointer fragment are revealed as they are. -/
theorem revealFrags_noFrag {m : Mem} : ∀ {bs : List AByte}, bs.all (fun x => !isFrag x) = true →
    Mem.RevealFrags m bs m
  | [], _ => .nil
  | x :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .other (fun p i hx => by subst hx; simp [isFrag] at h) (revealFrags_noFrag h.2)

/-- `long main(void) { long a; long *z; a = (long)&a;` (the object holds a
pointer to itself) `for (i < 8) ((unsigned char *)&z)[i] = ((unsigned char *)&a)[i];
*(long *)z = 42; return a; }`, unrolled. The byte reads expose `a`; the
pointer read back from `z`'s integer bytes gets `a`'s provenance by the
integer-to-pointer rule, and the store through it changes `a`. -/
def bytecopyBody : Stmt :=
  .scope "a" 8 (.scope "z" 8 (
    .seq (.store .ptr (.var "a") (.var "a"))
    (.seq (.ptrAdd "p" (.var "a") (.const 0))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 0))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 1))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 1))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 2))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 2))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 3))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 3))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 4))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 4))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 5))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 5))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 6))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 6))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.ptrAdd "p" (.var "a") (.const 7))
    (.seq (.load "t" .u8 (.var "p"))
    (.seq (.ptrAdd "q" (.var "z") (.const 7))
    (.seq (.store .u8 (.var "q") (.var "t"))
    (.seq (.load "r" .ptr (.var "z"))
    (.seq (.store .i64 (.var "r") (.const 42))
    (.seq (.load "v" .i64 (.var "a"))
    (.ret (.var "v")))))))))))))))))))))))))))))))))))))))

def bytecopyMain : Func := { params := [], body := bytecopyBody, exported := true }

def bytecopyProg : Prog := { funcs := [("main", bytecopyMain)], globals := [] }

theorem bytecopy_spike (fm : FloatModel) : ∃ m, Star (lts fm bytecopyProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut 42] (.wait [] m) := by
  apply Exists.intro
  refine Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Star.silent (.scope (by decide) (by exact ⟨fun _ => 0x1FE8, consistent_of rfl (by place) (by place)⟩)) ?_
  refine Star.silent (.scope (by decide) (by exact ⟨fun b => if b = 0 then 0x1FE8 else 0x1FE0, consistent_of rfl (by place) (by place)⟩)) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (a := 0x1FE8) (.fresh rfl rfl rfl (validAddr_of (fun b' blk' hne hb => by
        have hne' : b' ≠ 0 := hne
        by_cases h1 : b' = 1
        · subst h1; simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes] at hb; rw [← hb]
        · simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes, hne', h1] at hb) (by decide) (by decide) (by decide)
      (fun b => if b = 0 then 0x1FE8 else 0x1FE0) (consistent_of rfl (by place) (by place)) rfl)) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide)
    (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.ptrAdd rfl rfl (.blk rfl rfl (by decide) (by decide))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.ptrInts rfl (revealFrags_noFrag rfl) rfl
    (.one (b := 0) (a := 0x1FE8) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ fun b' blk' a' hc => by
      obtain ⟨hb, -, he, -⟩ := hc
      by_cases h0 : b' = 0
      · exact h0
      by_cases h1 : b' = 1
      · subst h1; simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes] at hb; rw [← hb] at he; cases he
      · simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes, h0, h1] at hb)))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.seq) ?_
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.int (by decide) (exposeFrags_noFrag rfl) rfl))) ?_
  refine Star.silent (.skipSeq) ?_
  refine Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
  refine Star.event (.retOut (by simp) (.int .nil) (closure_dead fun b blk hb => ?_)) (.refl _)
  by_cases h0 : b = 0
  · subst h0; simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes] at hb; rw [← hb]
  by_cases h1 : b = 1
  · subst h1; simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes] at hb; rw [← hb]
  · simp [Mem.alloc, Mem.update, Mem.empty, Mem.commit, Mem.commitAdd, Mem.free, Mem.setBytes, Mem.bumpAmb, freeAll, Cont.scopes, h0, h1] at hb

/-! ### Pointer equality -/

/-- Two unrevealed 1-byte objects. -/
def twoBytes : Mem :=
  ((Mem.empty.alloc 1).1.alloc 1).1

/-- One past the end of a 1-byte object is 1 modulo 8 and the start of
another is 0 modulo 8, so no placement makes them equal: the comparison
is `false`, not unspecified. -/
theorem not_mayAlias_one_byte : ¬ Mem.MayAlias twoBytes (.blk 0 1) (.blk 1 0) := by
  rintro ⟨pl, ⟨hblk, -, -⟩, he⟩
  have h0 := (hblk 0 _ rfl).1
  have h1 := (hblk 1 _ rfl).1
  have he' : pl 0 + 1 = pl 1 + 0 := of_decide_eq_true he
  simp only [VerifiedCC.Spike.blockAlign] at h0 h1
  omega

theorem ptrEq_one_byte (r : Bool) (h : Mem.PtrEq twoBytes (.blk 0 1) (.blk 1 0) r) : r = false := by
  cases h with
  | known _ _ _ ha => simp [twoBytes, Mem.ptrAddr, Mem.alloc, Mem.update, Mem.empty] at ha
  | unknownNe => rfl
  | unknownMay _ _ _ _ hm _ => exact absurd hm not_mayAlias_one_byte

/-- Two unrevealed 8-byte objects: one past the end of the first may be the
start of the second. -/
def twoWords : Mem := ((Mem.empty.alloc 8).1.alloc 8).1

/-- `twoWords` after `&A[8] == &B[0]` returned `true`. -/
def twoWordsEq : Mem := twoWords.observe (.blk 0 8) (.blk 1 0) true

/-- A placement in which the comparison holds: `A` at 8, `B` at 16. -/
theorem twoWordsEq_consistent : Mem.Consistent twoWordsEq fun b => if b = 0 then 8 else 16 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold twoWordsEq twoWords; place
  · unfold twoWordsEq twoWords; place
  · intro c hc
    simp [twoWordsEq, Mem.observe, twoWords, Mem.alloc, Mem.update, Mem.empty] at hc
    subst hc; decide

/-- Once `&A[8] == &B[0]` has returned `true`, comparing the same pointers
again (neither lifetime has ended) returns `true` again: one placement
explains both results. -/
theorem ptrEq_repeats (r : Bool) (h : Mem.PtrEq twoWordsEq (.blk 0 8) (.blk 1 0) r) : r = true := by
  cases h with
  | known _ _ _ ha => simp [twoWordsEq, Mem.observe, twoWords, Mem.ptrAddr, Mem.alloc, Mem.update, Mem.empty] at ha
  | unknownNe _ _ _ _ hna => exact absurd ⟨_, twoWordsEq_consistent, by decide⟩ hna
  | unknownMay _ _ _ _ _ hpw =>
    obtain ⟨pl, ⟨-, -, hc⟩, he⟩ := hpw
    rw [← he]
    exact hc _ (List.mem_cons_self ..)

/-! ### A comparison step constrains later revelation -/

/-- The two blocks of `twoWords`, as allocated (unrevealed). -/
def wordA : Block :=
  { size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0, died := none }

def wordB : Block := { wordA with born := 1 }

/-- Locals holding one past the end of `A` and the start of `B`. -/
def eqEnv : Locals := (Locals.set (fun _ => .undef) "p" (.ptr (.blk 0 8))).set "q" (.ptr (.blk 1 0))

/-- A real `ptrEq` step from two live unrevealed objects: `&A[8] == &B[0]`
may return `true` (some placement puts `B` right after `A`), and the step
records the outcome, leaving `twoWordsEq`. -/
theorem ptrEq_step_true (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) :
    Step fm P genv (.run (.ptrEq "r" (.var "p") (.var "q")) .stop eqEnv [] twoWords) none
      (.run .skip .stop (eqEnv.set "r" (.int 1)) [] twoWordsEq) :=
  .ptrEq (p := .blk 0 8) (q := .blk 1 0) (r := true) rfl rfl
    (.unknownMay ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (fun _ _ _ ⟨h1, h2⟩ => by cases h1; cases h2) (Or.inl rfl)
      ⟨_, consistent_of (pl := fun b => if b = 0 then 8 else 16) rfl (by unfold twoWords; place)
        (by unfold twoWords; place), by decide⟩
      ⟨_, consistent_of (pl := fun b => if b = 0 then 8 else 16) rfl (by unfold twoWords; place)
        (by unfold twoWords; place), by decide⟩)

/-- After the step, `A` revealed at 8 (consistent with the result). -/
def twoWordsEqA : Mem := twoWordsEq.update 0 { wordA with addr := some 8 }

theorem reveal_A_after_eq : Mem.Reveal twoWordsEq 0 twoWordsEqA 8 :=
  .fresh (blk := wordA) rfl rfl rfl (validAddr_of (fun b' blk' hne hb => by
      have hne' : b' ≠ 0 := hne
      by_cases h1 : b' = 1
      · subst h1; simp [twoWordsEq, twoWords, Mem.observe, Mem.alloc, Mem.update, Mem.empty] at hb; rw [← hb]
      · simp [twoWordsEq, twoWords, Mem.observe, Mem.alloc, Mem.update, Mem.empty, hne', h1] at hb)
    (by decide) (by decide) (by decide) _ twoWordsEq_consistent rfl)

/-- `B` can then be revealed only where the comparison said, right after
`A`: not at 24 (disjoint from `A`, and a valid address had the comparison
not been made, `reveal_B_without_eq`), ... -/
theorem no_reveal_B_inconsistent : ¬ ∃ m', Mem.Reveal twoWordsEqA 1 m' 24 := by
  rintro ⟨m', h⟩
  cases h with
  | known hb _ ha => simp [twoWordsEqA, twoWordsEq, twoWords, Mem.observe, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; cases ha
  | fresh _ _ _ hv =>
    obtain ⟨-, -, -, -, pl, ⟨hblk, -, hc⟩, hpl⟩ := hv
    have h0 : pl 0 = 8 := (hblk 0 { wordA with addr := some 8 } (by simp [twoWordsEqA, Mem.update])).2.2.2 8 rfl
    have he := hc _ (List.mem_cons_self ..)
    simp only [Mem.locOf] at he
    have : pl 0 + 8 = pl 1 + 0 := of_decide_eq_true he
    omega

/-- ... but at 16. -/
theorem reveal_B_consistent : ∃ m', Mem.Reveal twoWordsEqA 1 m' 16 := by
  refine ⟨_, .fresh (blk := wordB) rfl rfl rfl ⟨by decide, by decide, by decide, fun b' blk' a' hne hb ha _ => ?_,
    fun b => if b = 0 then 8 else 16, ⟨?_, ?_, ?_⟩, rfl⟩⟩
  · by_cases h0 : b' = 0
    · subst h0; simp [twoWordsEqA, Mem.update] at hb; subst hb; cases ha; right; decide
    · have hne' : b' ≠ 1 := hne
      simp [twoWordsEqA, twoWordsEq, twoWords, Mem.observe, Mem.alloc, Mem.update, Mem.empty, h0, hne'] at hb
  · unfold twoWordsEqA twoWordsEq twoWords wordA; place
  · unfold twoWordsEqA twoWordsEq twoWords wordA; place
  · intro c hc
    simp [twoWordsEqA, twoWordsEq, Mem.observe, Mem.update, twoWords, Mem.alloc, Mem.empty] at hc
    subst hc; decide

/-- Without the comparison, `B` could be revealed at 24. -/
theorem reveal_B_without_eq : ∃ m', Mem.Reveal (twoWords.update 0 { wordA with addr := some 8 }) 1 m' 24 := by
  refine ⟨_, .fresh (blk := wordB) rfl rfl rfl ⟨by decide, by decide, by decide, fun b' blk' a' hne hb ha _ => ?_,
    fun b => if b = 0 then 8 else 24, consistent_of rfl ?_ ?_, rfl⟩⟩
  · by_cases h0 : b' = 0
    · subst h0; simp [Mem.update] at hb; subst hb; cases ha; right; decide
    · have hne' : b' ≠ 1 := hne
      simp [twoWords, Mem.alloc, Mem.update, Mem.empty, h0, hne'] at hb
  · unfold twoWords wordA; place
  · unfold twoWords wordA; place

/-! ### Environment accesses are taken in order -/

/-- The shared byte of `oneByte`: address 8, holding 5. -/
def oneByteBlk : Block :=
  { size := 1, contents := fun _ => .int 5, alive := true, addr := some 8, exposed := true, born := 0,
    died := none, shared := true }

/-- One shared live byte at address 8, holding 5. -/
def oneByte : Mem := { blocks := fun b => if b = 0 then some oneByteBlk else none, next := 1, clock := 1 }

/-- A memory whose blocks are all shared is closed under sharing. -/
theorem closed_of_allShared {m : Mem} {roots : List Val} (h : ∀ b blk, m.blocks b = some blk → blk.shared = true) :
    ∀ b blk, Mem.Reachable m roots b → m.blocks b = some blk → blk.shared = true :=
  fun b blk _ hb => h b blk hb

/-- A read of an integer byte of a memory closed under sharing sees that byte and changes nothing. -/
theorem readOK_int {m : Mem} {a b base : Nat} {blk : Block} {w : BitVec 8} (he : Mem.SharedAt m a b blk base)
    (hw : blk.contents (a - base) = .int w)
    (hc : ∀ b blk, Mem.Reachable m [] b → m.blocks b = some blk → blk.shared = true) : Mem.ReadOK m a w m :=
  ⟨b, blk, base, m, he, by rw [hw]; exact .other (by intro p i h; cases h) .nil, Or.inl (by rw [hw]; rfl), .done hc⟩

/-- Conversely, a read of a memory closed under sharing, at an address
whose shared bytes are integers, sees one of them and changes nothing. -/
theorem readOK_int_inv {m m' : Mem} {a : Nat} {v : BitVec 8} (h : Mem.ReadOK m a v m')
    (hc : ∀ b blk, Mem.Reachable m [] b → m.blocks b = some blk → blk.shared = true)
    (hint : ∀ b blk base, Mem.SharedAt m a b blk base → ∃ w, blk.contents (a - base) = .int w) :
    m' = m ∧ ∃ b blk base, Mem.SharedAt m a b blk base ∧ blk.contents (a - base) = .int v := by
  obtain ⟨b, blk, base, m₁, he, hef, hv, hcl⟩ := h
  obtain ⟨w, hw⟩ := hint b blk base he
  rw [hw] at hef hv
  cases hef with
  | other _ hn =>
    cases hn
    refine ⟨Bridge.exposeClosure_eq hc hcl, b, blk, base, he, ?_⟩
    rw [hw]; simp [Mem.intByte] at hv; rw [hv]

theorem oneByte_closed : ∀ b blk, Mem.Reachable oneByte [] b → oneByte.blocks b = some blk → blk.shared = true :=
  closed_of_allShared fun b blk hb => by
    simp only [oneByte] at hb; split at hb <;> cases hb; rfl

theorem oneByte_sharedAt {a : Nat} {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt oneByte a b blk base) : a = 8 ∧ b = 0 ∧ blk = oneByteBlk ∧ base = 8 := by
  obtain ⟨hb, -, -, ha, h1, h2⟩ := h
  by_cases h0 : b = 0
  · subst h0; simp [oneByte] at hb; subst hb
    simp only [oneByteBlk, Option.some.injEq] at ha h1 h2; subst ha
    exact ⟨by omega, rfl, rfl, rfl⟩
  · simp [oneByte, h0] at hb

theorem oneByte_int {a : Nat} {b : BlockId} {blk : Block} {base : Nat} (h : Mem.SharedAt oneByte a b blk base) :
    ∃ w, blk.contents (a - base) = .int w := by
  obtain ⟨-, -, rfl, -⟩ := oneByte_sharedAt h
  exact ⟨5, rfl⟩

/-- A read of the shared byte that sees it, then a read outside shared
memory: a contract violation. -/
theorem envBad_after_match : Mem.EnvBadAccess oneByte [.read 8 5, .read 100 0] :=
  .read (readOK_int (b := 0) (blk := oneByteBlk) (base := 8) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl
      oneByte_closed)
    (.readBad fun _ _ _ h => by have := (oneByte_sharedAt h).1; omega)

/-- The environment writes 6 to the shared byte and then reads it back:
the read sees its own write (accesses are applied in order). -/
theorem read_after_write : ∃ m', Mem.EnvAccesses oneByte [.write 8 6, .read 8 6] m' :=
  ⟨_, .write (b := 0) (blk := oneByteBlk) (base := 8) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
    (.read (readOK_int (b := 0) (blk := Mem.setBytes oneByteBlk 0 [.int 6]) (base := 8)
      ⟨by simp [Mem.update], rfl, rfl, rfl, by decide, by decide⟩ (by simp [Mem.setBytes])
      (closed_of_allShared fun b blk hb => by
        by_cases h0 : b = 0
        · subst h0; simp [Mem.update] at hb; subst hb; rfl
        · simp [Mem.update, oneByte, h0] at hb)) .nil)⟩

/-- Before the write, reading 6 is impossible: the byte holds 5. -/
theorem no_read_before_write : ¬ ∃ m', Mem.EnvAccesses oneByte [.read 8 6, .write 8 6] m' := by
  rintro ⟨m', h⟩
  cases h with
  | read hr _ =>
    obtain ⟨-, b, blk, base, he, hv⟩ := readOK_int_inv hr oneByte_closed fun _ _ _ h => oneByte_int h
    obtain ⟨-, rfl, rfl, rfl⟩ := oneByte_sharedAt he
    simp [oneByteBlk] at hv

/-- A read of the shared byte that disagrees with it, then a read outside
shared memory: no source step makes this response, neither a return nor a
contract violation. -/
theorem no_step_after_mismatch (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (x : Var)
    (k : Cont) (env : Locals) (v : BitVec 64) (s : State) :
    ¬ Step fm P genv (.wait [.pending x k env] oneByte) (some (.extRet v [.read 8 6, .read 100 0])) s := by
  have hbad : ∀ m', ¬ Mem.ReadOK oneByte 8 6 m' := by
    intro m' hr
    obtain ⟨-, b, blk, base, he, hv⟩ := readOK_int_inv hr oneByte_closed fun _ _ _ h => oneByte_int h
    obtain ⟨-, rfl, rfl, rfl⟩ := oneByte_sharedAt he
    simp [oneByteBlk] at hv
  intro h
  cases h with
  | extRet hr => cases hr with | read h _ => exact hbad _ h
  | envBad hv =>
    cases hv with
    | readBad h => exact h 0 oneByteBlk 8 ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
    | read h _ => exact hbad _ h

/-! ### Exposure is sharing at the next transfer of control -/

/-- The byte of `oneByte`, exposed (its address was cast to an integer by
the unit) but not yet shared with the environment. -/
def castByteBlk : Block := { oneByteBlk with shared := false }

def castByte : Mem := { blocks := fun b => if b = 0 then some castByteBlk else none, next := 1, clock := 1 }

/-- `castByte` once the sharing closure has shared its byte. -/
theorem castByte_closure (roots : List Val) :
    Mem.ExposeClosure roots castByte (castByte.update 0 { castByteBlk with exposed := true, shared := true }) :=
  .step (.mk ⟨⟨_, rfl, rfl⟩, Or.inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl))
    (.done (closed_of_allShared fun b blk hb => by
      by_cases h0 : b = 0
      · subst h0; simp [Mem.update] at hb; subst hb; rfl
      · simp [Mem.update, castByte, h0] at hb))

/-- An object whose address the unit cast to an integer is exposed, so at
the next transfer of control the environment may reach it (PNVI-ae-udi: it
may cast any integer to a pointer), whatever values cross the boundary:
here none. -/
theorem exposed_shared_at_call :
    ∃ m', Mem.ExposeClosure [] castByte m' ∧ ∃ m'', Mem.EnvAccesses m' [.read 8 5] m'' :=
  ⟨_, castByte_closure [], _, .read (readOK_int (b := 0) (base := 8)
    ⟨by simp [Mem.update]; rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl
    (closed_of_allShared fun b blk hb => by
      by_cases h0 : b = 0
      · subst h0; simp [Mem.update] at hb; subst hb; rfl
      · simp [Mem.update, castByte, h0] at hb)) .nil⟩

/-- The tagged case: the unit passes `addr | 7` for the byte's address 8;
the environment strips the tag and reads the byte. This is not a contract
violation: the byte is exposed, hence shared at the call. -/
theorem tagged_int_escape :
    ∃ m', Mem.ExposeClosure [.int (8 ||| 7)] castByte m' ∧ ∃ m'', Mem.EnvAccesses m' [.read 8 5] m'' :=
  ⟨_, castByte_closure _, _, .read (readOK_int (b := 0) (base := 8)
    ⟨by simp [Mem.update]; rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl
    (closed_of_allShared fun b blk hb => by
      by_cases h0 : b = 0
      · subst h0; simp [Mem.update] at hb; subst hb; rfl
      · simp [Mem.update, castByte, h0] at hb)) .nil⟩

/-! ### An ambiguous pointer outlives one candidate -/

/-- Exposed blocks `A` (block 0, at 8) and `B` (block 1, at 16), adjacent,
eight bytes each; `B`'s lifetime has ended, `A`'s has not, and the
ambiguity `0` of `amb 0 1 0` (an integer-to-pointer cast of 16 made while
both were alive) is unresolved. -/
def ambBlkA : Block :=
  { size := 8, contents := fun _ => .int 0, alive := true, addr := some 8, exposed := true, born := 0,
    died := none }

def ambBlkB : Block :=
  { size := 8, contents := fun _ => .int 0, alive := false, addr := some 16, exposed := true, born := 1,
    died := some 2 }

def ambMem : Mem :=
  { blocks := fun b => if b = 0 then some ambBlkA else if b = 1 then some ambBlkB else none,
    next := 2, clock := 3, ambNext := 1 }

/-- The first use after `B` died reads the pointer as one past the end of
`A`, the candidate still alive. -/
theorem amb_norm_dead : ambMem.norm (.amb 0 1 0) = .blk 0 8 := rfl

/-- It is usable: live, ... -/
theorem amb_live : Mem.LivePtr ambMem (ambMem.norm (.amb 0 1 0)) := ⟨ambBlkA, rfl, rfl⟩

/-- ... converts to its address (`B`'s former start, one past the end of `A`), ... -/
theorem amb_toInt : ∃ m', Mem.PtrToInt ambMem (ambMem.norm (.amb 0 1 0)) m' 16 :=
  ⟨_, .blk (blk := ambBlkA) (a := 8) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)⟩

/-- ... compares equal to one past the end of `A`, ... -/
theorem amb_eq : Mem.PtrEq ambMem (ambMem.norm (.amb 0 1 0)) (ambMem.norm (.blk 0 8)) true :=
  .sameBlock ⟨ambBlkA, rfl, rfl⟩

/-- ... steps back into `A`, and adding zero keeps it, ... -/
theorem amb_down : Mem.PtrAdd ambMem (ambMem.norm (.amb 0 1 0)) (-1) (.blk 0 7) :=
  .blk (blk := ambBlkA) rfl rfl (by decide) (by decide)

theorem amb_zero : Mem.PtrAdd ambMem (ambMem.norm (.amb 0 1 0)) 0 (.blk 0 8) :=
  .blk (blk := ambBlkA) rfl rfl (by decide) (by decide)

/-- ... but cannot step forward into `B` or be dereferenced (that would
need `B`). -/
theorem amb_no_up (p' : Ptr) : ¬ Mem.PtrAdd ambMem (ambMem.norm (.amb 0 1 0)) 1 p' := by
  intro h
  cases h with
  | blk hb _ _ h1 => simp [ambMem] at hb; subst hb; simp [ambBlkA, Mem.blockSize, ambMem] at h1

theorem amb_no_load (m' : Mem) (v : Val) : ¬ Mem.Load ambMem .u8 (.amb 0 1 0) m' v := by
  rintro ⟨hR, -, -⟩
  cases hR with
  | blk hb _ h1 _ => simp [ambMem] at hb; subst hb; simp [ambBlkA, Mem.Chunk.size, Mem.blockSize, ambMem] at h1

/-! ### An unresolved ambiguous pointer reaching the environment -/

/-- `ambMem` with `B` still alive: `amb 0 1 0` is unresolved, both
candidates alive. -/
def ambMemLive : Mem :=
  { blocks := fun b => if b = 0 then some ambBlkA else if b = 1 then some { ambBlkB with alive := true, died := none }
      else none,
    next := 2, clock := 2, ambNext := 1 }

/-- Passed to the environment, the unresolved pointer lets it reach both
candidates (through the pointer itself, not only because both are exposed):
the environment may subtract one and read `A`'s last byte, or dereference
it and read `B`. -/
theorem amb_escape_both :
    Mem.Reachable ambMemLive [.ptr (.amb 0 1 0)] 0 ∧ Mem.Reachable ambMemLive [.ptr (.amb 0 1 0)] 1 :=
  ⟨⟨⟨_, rfl, rfl⟩, Or.inr (Or.inl ⟨_, List.mem_singleton_self _, Or.inr ⟨0, 1, 0, rfl, Or.inl rfl⟩⟩)⟩,
   ⟨⟨_, rfl, rfl⟩, Or.inr (Or.inl ⟨_, List.mem_singleton_self _, Or.inr ⟨0, 1, 0, rfl, Or.inr rfl⟩⟩)⟩⟩

/-! ### Sharing through memory needs a whole pointer -/

/-- A shared 8-byte block at address 8 holding one fragment of a pointer
to block 1 and seven zero bytes. -/
def loneFragBlk : Block :=
  { size := 8, contents := fun i => if i = 0 then .frag (.blk 1 0) 0 else .int 0, alive := true,
    addr := some 8, exposed := true, born := 0, died := none, shared := true }

/-- A private live 8-byte block. -/
def privBlk : Block :=
  { size := 8, contents := fun _ => .int 0, alive := true, addr := none, exposed := false, born := 1,
    died := none }

/-- Block 0 is `blk0`, shared; block 1 is `privBlk`, private. -/
def fragMem (blk0 : Block) : Mem :=
  { blocks := fun b => if b = 0 then some blk0 else if b = 1 then some privBlk else none,
    next := 2, clock := 2 }

/-- The lone fragment carries no usable address: block 1 is not reachable. -/
theorem lone_fragment_private : ¬ Mem.Reachable (fragMem loneFragBlk) [] 1 := by
  rintro ⟨-, ⟨blk, hb, hx⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hs, hi, hw⟩⟩
  · simp [fragMem] at hb; subst hb; simp [privBlk] at hx
  · cases hv
  · by_cases h0 : b' = 0
    · subst h0; simp only [fragMem] at hb'; cases hb'
      have : i = 0 := by simp [loneFragBlk] at hi; omega
      subst this
      obtain ⟨p, hw, -⟩ := hw
      have : Mem.wholePtr (Mem.getBytes loneFragBlk 0 8) = none := by decide
      rw [this] at hw; cases hw
    · by_cases h1 : b' = 1
      · subst h1; simp [fragMem] at hb'; subst hb'; simp [privBlk] at hs
      · simp [fragMem, h0, h1] at hb'

/-- With all eight fragments in order, block 1 is reachable. -/
theorem whole_pointer_reaches :
    Mem.Reachable (fragMem { loneFragBlk with contents := fun i => .frag (.blk 1 0) i }) [] 1 :=
  ⟨⟨_, rfl, rfl⟩, Or.inr (Or.inr ⟨0, _, 0, rfl, rfl, rfl, by decide, ⟨.blk 1 0, by decide, Or.inl ⟨0, rfl⟩⟩⟩)⟩

/-- An integer crossing the boundary designates no block that is not
exposed: block 1 of `fragMem` has no address, so no integer can find it. -/
theorem int_root_unexposed (v : BitVec 64) : ¬ Mem.Reachable (fragMem loneFragBlk) [.int v] 1 := by
  rintro ⟨hl, hx | ⟨v', hv, hr⟩ | hw⟩
  · exact lone_fragment_private ⟨hl, Or.inl hx⟩
  · simp only [List.mem_singleton] at hv; subst hv; exact hr
  · exact lone_fragment_private ⟨hl, Or.inr (Or.inr hw)⟩

/-! ### The environment's reads of pointer fragments choose an address -/

/-- The low byte of an address. -/
def lowByte (a : Nat) : BitVec 8 := (Mem.bytesOf (BitVec.ofNat 64 a)).getD 0 0

theorem lowByte_ne_one {a : Nat} (h : a % 8 = 0) : lowByte a ≠ 1 := by
  intro he
  rw [lowByte, Bridge.bytesOf_getD_zero] at he
  have := congrArg BitVec.toNat he
  simp [BitVec.toNat_setWidth] at this
  omega

/-- The shape of `fragMem loneFragBlk` while the environment reads it:
block 0 unchanged at 8, block 1 live, of size 8, at `oa` if revealed (and
then at or above 16, clear of block 0), nothing else. -/
def LoneOK (m : Mem) (oa : Option Nat) : Prop :=
  (∃ blk0, m.blocks 0 = some blk0 ∧ blk0.contents = loneFragBlk.contents ∧ blk0.addr = some 8 ∧
    blk0.size = 8 ∧ blk0.alive = true ∧ blk0.died = none ∧ blk0.shared = true) ∧
  (∃ blk1, m.blocks 1 = some blk1 ∧ blk1.alive = true ∧ blk1.size = 8 ∧ blk1.addr = oa) ∧
  (∀ b, 2 ≤ b → m.blocks b = none) ∧ (∀ a, oa = some a → 16 ≤ a ∧ a % 8 = 0)

theorem LoneOK.grow {m m' : Mem} {oa : Option Nat} (h : LoneOK m oa) (hg : Bridge.Grow m m') {a : Nat}
    (hex1 : ∃ blk1', m'.blocks 1 = some blk1' ∧ blk1'.addr = some a) (ha : 16 ≤ a ∧ a % 8 = 0) :
    LoneOK m' (some a) := by
  obtain ⟨⟨blk0, h0, hc0, ha0, hs0, hl0, hd0, hsh0⟩, ⟨blk1, h1, hl1, hs1, -⟩, hn, -⟩ := h
  obtain ⟨blk0', h0', e1, e2, e3, -, e5, -, e7⟩ := hg.same 0 blk0 h0
  obtain ⟨blk0'', h0'', hsh0'⟩ := hg.shared 0 blk0 h0 hsh0
  obtain rfl : blk0' = blk0'' := Option.some.inj (h0'.symm.trans h0'')
  obtain ⟨blk1', h1', f1, f2, -⟩ := hg.same 1 blk1 h1
  obtain ⟨blk1'', h1'', ha'⟩ := hex1
  rw [h1''] at h1'; cases h1'
  exact ⟨⟨blk0', h0', by rw [e3, hc0], e7 8 ha0, by rw [e1, hs0], by rw [e2, hl0], by rw [e5, hd0], hsh0'⟩,
    ⟨blk1', h1'', by rw [f2, hl1], by rw [f1, hs1], ha'⟩,
    fun b hb => (hg.none_iff b).2 (hn b hb), fun x hx => by cases hx; exact ha⟩

theorem fragMem_loneOK : LoneOK (fragMem loneFragBlk) none :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩, by
    intro b hb
    have h0 : b ≠ 0 := fun h => by subst h; exact absurd hb (by decide)
    have h1 : b ≠ 1 := fun h => by subst h; exact absurd hb (by decide)
    simp [fragMem, h0, h1], fun _ h => by cases h⟩

/-- A read of address 8 in a memory of this shape sees the low byte of the
address of block 1, revealing it if it was not yet revealed (at an aligned
address clear of block 0); the memory keeps the shape, with that address. -/
theorem loneOK_read {m m' : Mem} {oa : Option Nat} {v : BitVec 8} (h : LoneOK m oa)
    (hr : Mem.ReadOK m 8 v m') :
    ∃ a, (∀ a', oa = some a' → a' = a) ∧ v = lowByte a ∧ LoneOK m' (some a) := by
  have hL := h
  obtain ⟨⟨blk0, h0, hc0, ha0, hs0, hl0, hd0, -⟩, ⟨blk1, h1, hl1, hs1, ha1⟩, hn, hge⟩ := h
  obtain ⟨b, blk, base, m₁, he, hef, hv, hcl⟩ := hr
  have hg₁ := Bridge.exposeFrags_grow hef
  have hg' := Bridge.exposeClosure_grow hcl
  obtain ⟨hb, -, -, hbase, hb1, hb2⟩ := he
  -- The byte read is block 0's first byte, a fragment of the pointer to block 1.
  have hb0 : b = 0 := by
    by_cases e0 : b = 0
    · exact e0
    · by_cases e1 : b = 1
      · subst e1; rw [h1] at hb; cases hb; rw [ha1] at hbase; subst hbase
        obtain ⟨h16, -⟩ := hge base rfl
        omega
      · rw [hn b (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero e0) (Ne.symm e1)))] at hb; cases hb
  subst hb0; rw [h0] at hb; cases hb; rw [ha0] at hbase; cases hbase
  have hx : blk0.contents (8 - 8) = .frag (.blk 1 0) 0 := by rw [hc0]; rfl
  rw [hx] at hef hv
  have hlive : Mem.LivePtr m (m.norm (.blk 1 0)) := ⟨blk1, h1, hl1⟩
  cases hef with
  | fragDead hd _ => exact absurd hlive hd
  | other hne _ => exact absurd rfl (hne _ _)
  | @fragLive _ m₂ _ _ _ _ _ _ hpi hn' =>
    cases hn'
    rw [show m.norm (.blk 1 0) = .blk 1 0 from rfl] at hpi
    cases hpi with
    | @blk _ _ _ a _ hb' _ hE =>
      rw [h1] at hb'; cases hb'
      cases hE with
      | @mk m₃ blk₃ _ hR hb₃ =>
        have key : blk₃.addr = some a ∧ blk₃.alive = true ∧ (∀ x, oa = some x → x = a) ∧ 16 ≤ a ∧ a % 8 = 0 := by
          cases hR with
          | known hb hal ha =>
            rw [h1] at hb hb₃; cases hb; cases hb₃
            have hoa : oa = some a := by rw [← ha1, ha]
            exact ⟨ha, hal, fun x hx => by rw [hoa] at hx; cases hx; rfl, hge a hoa⟩
          | fresh hb hal ha hva =>
            rw [h1] at hb; cases hb
            simp [Mem.update] at hb₃; subst hb₃
            obtain ⟨h8, hpos, -, hdisj, -⟩ := hva
            have := hdisj 0 blk0 8 (by decide) h0 ha0 (by simp [Mem.lifetimesOverlap, hd0])
            rw [hs1, hs0] at this
            simp only [VerifiedCC.Spike.blockAlign] at h8
            refine ⟨rfl, hal, fun x hx => ?_, by omega, h8⟩
            rw [← ha1, ha] at hx; cases hx
        obtain ⟨hadd, hal₃, hoa, h16, h8⟩ := key
        refine ⟨a, hoa, ?_, hL.grow (hg₁.trans hg') ?_ ⟨h16, h8⟩⟩
        · simp [Mem.intByte, Mem.norm, Mem.ptrAddr, Mem.update, hadd, hal₃] at hv
          rw [← hv]; rfl
        · obtain ⟨blk', hb', -, -, -, -, -, -, ha'⟩ := hg'.same 1 { blk₃ with exposed := true } (by simp [Mem.update])
          exact ⟨blk', hb', ha' a (by simp [hadd])⟩

theorem LoneOK.sharedAt {m : Mem} {oa : Option Nat} (h : LoneOK m oa) : ∃ blk, Mem.SharedAt m 8 0 blk 8 := by
  obtain ⟨⟨blk0, h0, -, ha0, hs0, hl0, -, hsh0⟩, -⟩ := h
  exact ⟨blk0, h0, hl0, hsh0, ha0, by omega, by omega⟩

/-- Block 1 of `fragMem loneFragBlk` revealed at `a`, exposed and shared. -/
def privSharedAt (a : Nat) : Block := { privBlk with addr := some a, exposed := true, shared := true }

/-- `fragMem loneFragBlk` after the environment's first read of address 8
saw the low byte of `a`: block 1 is revealed at `a` and exposed by the
read, and shared by the closure after it. -/
def fragSharedAt (a : Nat) : Mem := (fragMem loneFragBlk).update 1 (privSharedAt a)

/-- `fragSharedAt 16`. -/
abbrev privShared : Block := privSharedAt 16
abbrev fragShared : Mem := fragSharedAt 16

theorem fragSharedAt_allShared (a : Nat) :
    ∀ b blk, (fragSharedAt a).blocks b = some blk → blk.shared = true := by
  intro b blk hb
  by_cases h0 : b = 0
  · subst h0; simp [fragSharedAt, fragMem, Mem.update] at hb; subst hb; rfl
  · by_cases h1 : b = 1
    · subst h1; simp [fragSharedAt, Mem.update] at hb; subst hb; rfl
    · simp [fragSharedAt, fragMem, Mem.update, h0, h1] at hb

theorem fragShared_allShared : ∀ b blk, fragShared.blocks b = some blk → blk.shared = true :=
  fragSharedAt_allShared 16

/-- A first read of address 8 may see the low byte of any aligned address
`a` clear of block 0: it reveals block 1 at `a`. -/
theorem lone_frag_read_at (a : Nat) (h8 : a % 8 = 0) (h16 : 16 ≤ a) (hlt : a + 8 < 2 ^ 64) :
    Mem.ReadOK (fragMem loneFragBlk) 8 (lowByte a) (fragSharedAt a) := by
  have hva : Mem.ValidAddr (fragMem loneFragBlk) 1 privBlk a := by
    refine ⟨by simpa [VerifiedCC.Spike.blockAlign] using h8, by omega, by simpa [privBlk] using hlt,
      fun b' blk' a' hne hb ha _ => ?_, fun b => if b = 0 then 8 else a, consistent_of rfl ?_ ?_, rfl⟩
    · by_cases h0 : b' = 0
      · subst h0; simp [fragMem] at hb; subst hb; simp [loneFragBlk] at ha; subst ha; right
        simp [privBlk, loneFragBlk]; omega
      · have hne' : b' ≠ 1 := hne
        simp [fragMem, h0, hne'] at hb
    · intro b blk hb
      by_cases h0 : b = 0
      · subst h0; simp [fragMem] at hb; subst hb; simp [loneFragBlk, VerifiedCC.Spike.blockAlign]
      · by_cases h1 : b = 1
        · subst h1; simp [fragMem] at hb; subst hb
          simp [privBlk, VerifiedCC.Spike.blockAlign, h0]; omega
        · simp [fragMem, h0, h1] at hb
    · intro b b' blk blk' hne hb hb' _ _
      by_cases h0 : b = 0
      · subst h0
        by_cases h1' : b' = 1
        · subst h1'; simp [fragMem] at hb hb'; subst hb hb'; left; simp [loneFragBlk]; omega
        · have h0' : b' ≠ 0 := fun h => hne h.symm
          simp [fragMem, h0', h1'] at hb'
      · by_cases h1 : b = 1
        · subst h1
          by_cases h0' : b' = 0
          · subst h0'; simp [fragMem] at hb hb'; subst hb hb'; right; simp [loneFragBlk, privBlk]; omega
          · have h1' : b' ≠ 1 := fun h => hne h.symm
            simp [fragMem, h0', h1'] at hb'
        · simp [fragMem, h0, h1] at hb
  have hx : loneFragBlk.contents (8 - 8) = .frag (.blk 1 0) 0 := rfl
  -- The read reveals block 1 at `a` and exposes it; the closure shares it.
  let X : Block := { privBlk with addr := some a }
  let m₁ := (fragMem loneFragBlk).update 1 X
  let Y : Block := { X with exposed := true }
  let m₂ := m₁.update 1 Y
  have hb₂ : m₂.blocks 1 = some Y := Bridge.update_self _ _ _
  have e₃ : m₂.update 1 { Y with exposed := true, shared := true } = fragSharedAt a := by
    simp only [m₂, m₁, Bridge.update_update]; rfl
  refine ⟨0, loneFragBlk, 8, m₂, ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rw [hx]
    exact .fragLive ⟨privBlk, rfl, rfl⟩
      (.blk (blk := privBlk) rfl (by decide) (.mk (.fresh rfl rfl rfl hva) (Bridge.update_self _ _ _))) .nil
  · rw [hx]; left; rfl
  · refine .step (.mk (b := 1) ⟨⟨_, hb₂, rfl⟩, Or.inl ⟨_, hb₂, rfl⟩⟩ hb₂ rfl
      (.mk (.known hb₂ rfl rfl) hb₂)) ?_
    rw [e₃]
    exact .done (closed_of_allShared (fragSharedAt_allShared a))

/-- Each of the two reads below is feasible on its own: seeing 16 (block 1
at 16) or seeing 24 (block 1 at 24). -/
theorem lone_frag_read_16 : ∃ m', Mem.EnvAccesses (fragMem loneFragBlk) [.read 8 16] m' :=
  ⟨_, .read (lone_frag_read_at 16 (by decide) (by decide) (by decide)) .nil⟩

theorem lone_frag_read_24 : ∃ m', Mem.EnvAccesses (fragMem loneFragBlk) [.read 8 24] m' :=
  ⟨_, .read (lone_frag_read_at 24 (by decide) (by decide) (by decide)) .nil⟩

/-- Two reads of the same byte, a fragment of an unrevealed pointer, that
see 16 and then 24, each the low byte of an aligned address clear of
block 0: the first fixes block 1's address, so no address explains both,
and the source accepts no such response. -/
theorem lone_frag_reads_inconsistent :
    ¬ ∃ m', Mem.EnvAccesses (fragMem loneFragBlk) [.read 8 16, .read 8 24] m' := by
  rintro ⟨m', h⟩
  cases h with
  | read h₁ h =>
    cases h with
    | read h₂ _ =>
      obtain ⟨a, -, hv, hL⟩ := loneOK_read fragMem_loneOK h₁
      obtain ⟨a', ha', hv', -⟩ := loneOK_read hL h₂
      rw [← ha' a rfl, ← hv] at hv'
      exact absurd hv' (by decide)

/-- Nor can the inconsistent pair of reads excuse a later access outside
shared memory as a contract violation. -/
theorem lone_frag_reads_not_envBad :
    ¬ Mem.EnvBadAccess (fragMem loneFragBlk) [.read 8 16, .read 8 24, .read 100 0] := by
  intro h
  cases h with
  | readBad h => obtain ⟨blk, he⟩ := fragMem_loneOK.sharedAt; exact h _ _ _ he
  | read h₁ h =>
    obtain ⟨a, -, hv, hL⟩ := loneOK_read fragMem_loneOK h₁
    cases h with
    | readBad h => obtain ⟨blk, he⟩ := hL.sharedAt; exact h _ _ _ he
    | read h₂ _ =>
      obtain ⟨a', ha', hv', -⟩ := loneOK_read hL h₂
      rw [← ha' a rfl, ← hv] at hv'
      exact absurd hv' (by decide)

/-- Address 100 is in no shared block after a read that saw 16. -/
theorem fragShared_not_sharedAt_100 (b : BlockId) (blk : Block) (base : Nat) :
    ¬ Mem.SharedAt fragShared 100 b blk base := by
  rintro ⟨hb, -, -, ha, h1, h2⟩
  by_cases h0 : b = 0
  · subst h0; simp [fragSharedAt, fragMem, Mem.update] at hb; subst hb
    simp [loneFragBlk] at ha; subst ha; simp [loneFragBlk] at h2
  · by_cases h1' : b = 1
    · subst h1'; simp [fragSharedAt, Mem.update] at hb; subst hb
      simp [privSharedAt] at ha; subst ha; simp [privSharedAt, privBlk] at h2
    · simp [fragSharedAt, fragMem, Mem.update, h0, h1'] at hb

/-- Control: after one feasible read, the access to address 100 is a
contract violation, so the rejection above is due to the inconsistent pair. -/
theorem lone_frag_read_then_bad : Mem.EnvBadAccess (fragMem loneFragBlk) [.read 8 16, .read 100 0] :=
  .read (lone_frag_read_at 16 (by decide) (by decide) (by decide)) (.readBad fragShared_not_sharedAt_100)

/-- Even one read cannot see 1: the fragment is the low byte of an aligned
address. -/
theorem lone_frag_read_misaligned : ¬ ∃ m', Mem.EnvAccesses (fragMem loneFragBlk) [.read 8 1] m' := by
  rintro ⟨m', h⟩
  cases h with
  | read h₁ _ =>
    obtain ⟨a, -, hv, hL⟩ := loneOK_read fragMem_loneOK h₁
    exact lowByte_ne_one (hL.2.2.2 a rfl).2 hv.symm

/-- Two reads that both see 16, the low byte of address 16: the first
reveals block 1 there, the second agrees. -/
theorem lone_frag_reads_consistent :
    ∃ m', Mem.EnvAccesses (fragMem loneFragBlk) [.read 8 16, .read 8 16] m' := by
  have hx : loneFragBlk.contents (8 - 8) = .frag (.blk 1 0) 0 := rfl
  have r₁ : Mem.ReadOK (fragMem loneFragBlk) 8 16 fragShared := lone_frag_read_at 16 (by decide) (by decide) (by decide)
  -- The second read finds block 1 revealed at 16 already, and changes nothing.
  have hbs : fragShared.blocks 1 = some privShared := Bridge.update_self _ _ _
  have e₄ : fragShared.update 1 { privShared with exposed := true } = fragShared := by
    simp only [fragShared, fragSharedAt, Bridge.update_update]; rfl
  have r₂ : Mem.ReadOK fragShared 8 16 fragShared := by
    refine ⟨0, loneFragBlk, 8, fragShared, ⟨by simp [fragSharedAt, fragMem, Mem.update], rfl, rfl, rfl,
      by decide, by decide⟩, ?_, ?_, .done (closed_of_allShared fragShared_allShared)⟩
    · rw [hx]
      have hpi := Mem.PtrToInt.blk (m := fragShared) (b := 1) (off := 0) (blk := privShared) (a := 16)
        hbs (by decide) (.mk (.known hbs rfl rfl) hbs)
      rw [e₄] at hpi
      exact .fragLive ⟨privShared, hbs, rfl⟩ hpi .nil
    · rw [hx]; left; rfl
  exact ⟨_, .read r₁ (.read r₂ .nil)⟩

/-! ### A guessed address (seventh review)

The environment reads the lone fragment (the low byte of block 1's
address, 16) and then writes address 16, guessing that the other bytes are
zero. Whether that write is inside shared memory depends on the bytes the
environment never read: if the read revealed block 1 at 16 it is, if at
`0x110` (the same low byte) it is not. The source has both executions
(`guess_write_ok`, `guess_write_bad`). That is not an artefact of the
rules: the source state and the event are the same whichever address the
target used, and a target that put block 1 at `0x110` and a private object
at 16 does let the environment corrupt that object, so the source must have
the violation for that target; it therefore has it for the target that put
block 1 at 16 too (docs/design/MEMORY-SPIKE.md, *Seventh review*). -/

/-- Address 16 is in block 1 once block 1 is revealed at 16. -/
theorem fragShared_sharedAt_16 : Mem.SharedAt fragShared 16 1 privShared 16 :=
  ⟨Bridge.update_self _ _ _, rfl, rfl, rfl, by decide, by decide⟩

/-- Address 16 is in no shared block once block 1 is revealed at `0x110`. -/
theorem fragSharedAt_110_not_sharedAt_16 (b : BlockId) (blk : Block) (base : Nat) :
    ¬ Mem.SharedAt (fragSharedAt 0x110) 16 b blk base := by
  rintro ⟨hb, -, -, ha, h1, h2⟩
  by_cases h0 : b = 0
  · subst h0; simp [fragSharedAt, fragMem, Mem.update] at hb; subst hb
    simp [loneFragBlk] at ha; subst ha; simp [loneFragBlk] at h2
  · by_cases h1' : b = 1
    · subst h1'; simp [fragSharedAt, Mem.update] at hb; subst hb
      simp [privSharedAt] at ha; subst ha; omega
    · simp [fragSharedAt, fragMem, Mem.update, h0, h1'] at hb

/-- The guessed write is a valid response when the read revealed block 1
at 16. -/
theorem guess_write_ok :
    ∃ m', Mem.EnvAccesses (fragMem loneFragBlk) [.read 8 16, .write 16 7] m' :=
  ⟨_, .read (lone_frag_read_at 16 (by decide) (by decide) (by decide)) (.write fragShared_sharedAt_16 .nil)⟩

/-- And a contract violation when it revealed block 1 at `0x110`, whose low
byte is also 16. -/
theorem guess_write_bad : Mem.EnvBadAccess (fragMem loneFragBlk) [.read 8 16, .write 16 7] := by
  have h : lowByte 0x110 = 16 := by decide
  have hr := lone_frag_read_at 0x110 (by decide) (by decide) (by decide)
  rw [h] at hr
  exact .read hr (.writeBad fragSharedAt_110_not_sharedAt_16)

/-! ### Word-wise copies keep initialised bytes -/

/-- A private 16-byte object whose byte 0 is 42 and every other byte
indeterminate. -/
def copyBlk : Block :=
  { size := 16, contents := fun i => if i = 0 then .int 42 else .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none }

def copyMem : Mem := { blocks := fun b => if b = 0 then some copyBlk else none, next := 1, clock := 1 }

/-- The word at offset 0, read as a 64-bit integer: partly indeterminate. -/
def copyWord : Val := .mixed (.int 42 :: List.replicate 7 .undef)

theorem copy_load : Mem.Load copyMem .i64 (.blk 0 0) copyMem copyWord :=
  .mk (.blk rfl rfl (by decide) (by decide)) rfl
    (.indet (by intro h; cases h) (exposeFrags_noFrag (by decide)) (by decide))

/-- Copying bytes 0 to 7 to bytes 8 to 15 with a 64-bit load and store,
then reading byte 8 as a character, gives 42: the store wrote back the
initialised byte. -/
theorem word_copy_keeps_byte :
    ∃ m₂ m₃, Mem.Load copyMem .i64 (.blk 0 0) copyMem copyWord ∧
      Mem.Store copyMem .i64 (.blk 0 8) copyWord m₂ ∧ Mem.Load m₂ .u8 (.blk 0 8) m₃ (.int 42) :=
  ⟨_, _, copy_load, .mk (.blk rfl rfl (by decide) (by decide)) rfl rfl,
    .mk (.blk (blk := Mem.setBytes copyBlk 8 (.int 42 :: List.replicate 7 .undef)) (Bridge.update_self _ _ _) rfl
        (by decide) (by decide)) (Bridge.update_self _ _ _)
      (by
        have h := Mem.Decode.int (m := (copyMem.update 0 (Mem.setBytes copyBlk 8 (.int 42 :: List.replicate 7 .undef))).commit (.blk 0 8) true)
          (c := .u8) (bs := [.int 42]) (ints := [42]) (by decide) (exposeFrags_noFrag rfl) rfl
        exact h)⟩

/-! ### Objects that cannot be placed -/

/-- An object of `2 ^ 64 - 8` bytes has no placement at all (aligned,
nonzero, one past the end representable): allocating it is the explicit
"object too large to place" UB, and there is no `scope` step. -/
theorem scope_too_large (genv : String → Option BlockId) (x : Var) (body : Stmt) (env : Locals) :
    MemOpUndefined genv (.scope x (2 ^ 64 - 8) body) env Mem.empty := by
  refine Or.inr ?_
  rintro ⟨pl, hblk, -, -⟩
  obtain ⟨h8, hpos, hlt, -⟩ := hblk 0 _ rfl
  simp only [VerifiedCC.Spike.blockAlign] at h8 hlt
  omega

/-- An object of `2 ^ 64 - 16` bytes fits, at address 8. -/
theorem scope_largest_fits : ∃ pl, Mem.Consistent (Mem.empty.alloc (2 ^ 64 - 16)).1 pl :=
  ⟨fun _ => 8, consistent_of rfl (by place) (by place)⟩

section ScopeSteps

variable (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (x : Var) (body : Stmt) (k : Cont)
  (env : Locals) (stk : List Frame)

/-- The normal `scope` rule has no successor for the unplaceable size:
every step from it is the "object too large to place" UB. -/
theorem scope_too_large_only_ub {e : Option Event} {s' : State}
    (h : Step fm P genv (.run (.scope x (2 ^ 64 - 8) body) k env stk Mem.empty) e s') : s' = .wrong := by
  cases h with
  | memUB _ => rfl
  | condUB hs _ => rcases hs with h | h <;> cases h
  | scope _ hpl =>
    exfalso
    obtain ⟨pl, hblk, -, -⟩ := hpl
    obtain ⟨h8, hpos, hlt, -⟩ := hblk 0 _ rfl
    simp only [VerifiedCC.Spike.blockAlign] at h8 hlt
    omega

/-- And the UB transition is taken. -/
theorem scope_too_large_step :
    Step fm P genv (.run (.scope x (2 ^ 64 - 8) body) k env stk Mem.empty) none .wrong :=
  .memUB (scope_too_large genv x body env)

/-- A feasible size steps normally: the object of `2 ^ 64 - 16` bytes is
allocated and the body runs. -/
theorem scope_largest_step :
    Step fm P genv (.run (.scope x (2 ^ 64 - 16) body) k env stk Mem.empty) none
      (.run body (.endScope (Mem.empty.alloc (2 ^ 64 - 16)).2 k)
        (env.set x (.ptr (.blk (Mem.empty.alloc (2 ^ 64 - 16)).2 0))) stk (Mem.empty.alloc (2 ^ 64 - 16)).1) :=
  .scope (by decide) scope_largest_fits

/-- But not as UB: the "too large to place" condition fails for it. -/
theorem scope_largest_not_ub : ¬ MemOpUndefined genv (.scope x (2 ^ 64 - 16) body) env Mem.empty :=
  fun h => h.elim (by decide) (· scope_largest_fits)

end ScopeSteps

/-! ### Arithmetic on pointers with empty provenance -/

/-- Adding anything, zero included, to a pointer with empty provenance has
no defined outcome (C11 6.5.6p8: it points into no object). -/
theorem addr_add_no_result (m : Mem) (a : BitVec 64) (k : Int) : ¬ ∃ p', Mem.PtrAdd m (.addr a) k p' := by
  rintro ⟨p', h⟩
  cases h

theorem null_add_zero_no_result (m : Mem) : ¬ ∃ p', Mem.PtrAdd m (.addr 0) 0 p' :=
  addr_add_no_result m 0 0

/-- So `r = q + 0` with `q` a pointer with empty provenance is UB at the
addition: `MemOpUndefined` holds, the step to `wrong` is taken, and no step
succeeds normally. -/
theorem addr_add_zero_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (env : Locals) (stk : List Frame) (m : Mem) (a : BitVec 64) (henv : env "q" = .ptr (.addr a)) :
    MemOpUndefined genv (.ptrAdd "r" (.var "q") (.const 0)) env m ∧
    Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k env stk m) none .wrong ∧
    ∀ e s', Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k env stk m) e s' → s' = .wrong := by
  have hub : MemOpUndefined genv (.ptrAdd "r" (.var "q") (.const 0)) env m := by
    intro p n hp hn
    simp [evalPtr, evalExpr, henv] at hp
    simp [evalInt, evalExpr] at hn
    subst hp hn
    simpa [Mem.norm] using addr_add_no_result m a _
  refine ⟨hub, .memUB hub, fun e s' h => ?_⟩
  cases h with
  | memUB _ => rfl
  | condUB hs _ => rcases hs with h | h <;> cases h
  | ptrAdd hp hn ha =>
    simp [evalPtr, evalExpr, henv] at hp
    simp [evalInt, evalExpr] at hn
    subst hp hn
    simp [Mem.norm] at ha
    exact absurd ⟨_, ha⟩ (addr_add_no_result m a _)

/-- `q = intToPtr 0; r = q + 0`: UB at the addition. -/
theorem null_add_zero_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (env : Locals) (stk : List Frame) (m : Mem) (henv : env "q" = .ptr (.addr 0)) :
    MemOpUndefined genv (.ptrAdd "r" (.var "q") (.const 0)) env m ∧
    Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k env stk m) none .wrong ∧
    ∀ e s', Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k env stk m) e s' → s' = .wrong :=
  addr_add_zero_ub fm P genv k env stk m 0 henv

/-- The cast itself is defined: `intToPtr 0` in a memory with no exposed
block yields the null pointer. -/
theorem intToPtr_zero_null : Mem.IntToPtr Mem.empty 0 (.addr 0) :=
  .none fun _ _ _ h => by cases h.1

/-- The two statements in sequence: `q = intToPtr 0` steps normally to the
null pointer, and then `r = q + 0` is UB, with no normal step. -/
theorem null_cast_then_add (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (env : Locals) (stk : List Frame) :
    Step fm P genv (.run (.intToPtr "q" (.const 0)) k env stk Mem.empty) none
      (.run .skip k (env.set "q" (.ptr (.addr 0))) stk Mem.empty.bumpAmb) ∧
    ∀ k', MemOpUndefined genv (.ptrAdd "r" (.var "q") (.const 0)) (env.set "q" (.ptr (.addr 0)))
        Mem.empty.bumpAmb ∧
      ∀ e s', Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k' (env.set "q" (.ptr (.addr 0))) stk
        Mem.empty.bumpAmb) e s' → s' = .wrong :=
  ⟨.intToPtr rfl intToPtr_zero_null, fun k' =>
    have h := null_add_zero_ub fm P genv k' (env.set "q" (.ptr (.addr 0))) stk Mem.empty.bumpAmb
      (by simp [Locals.set])
    ⟨h.1, h.2.2⟩⟩

/-- A non-null pointer with empty provenance plus zero is UB too: the
address 8, with no provenance, points into no object. -/
theorem addr_add_zero (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (k : Cont)
    (env : Locals) (stk : List Frame) (m : Mem) (henv : env "q" = .ptr (.addr 8)) :
    MemOpUndefined genv (.ptrAdd "r" (.var "q") (.const 0)) env m ∧
    Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k env stk m) none .wrong ∧
    ∀ e s', Step fm P genv (.run (.ptrAdd "r" (.var "q") (.const 0)) k env stk m) e s' → s' = .wrong :=
  addr_add_zero_ub fm P genv k env stk m 8 henv

end VerifiedCC.Spike.Examples
