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
* copying a pointer through bytes and dereferencing the copy
  (`bytecopy_spike`);
* reusing a dead stack slot: two objects of a `scope` in a loop get the same
  address (`reuse_spike`, `reuse_flat`);
* a callback during an external call (`callback_spike`, `callback_flat`);
* NaN bits: an operation with two permitted NaN results, both reachable,
  and constant propagation's folded result among them (`nan_spike_a`,
  `nan_spike_b`, `nan_folded`, `nan_flat_b`);
* pointer equality: one past the end of an unrevealed 1-byte object never
  compares equal to the start of another (`not_mayAlias_one_byte`); an
  unspecified comparison is recorded, and repeating it gives the same
  result (`ptrEq_repeats`); a real comparison step from two unrevealed
  objects records its outcome, and a later revelation must agree with it
  (`ptrEq_step_true`, `no_reveal_B_inconsistent`, `reveal_B_consistent`,
  `reveal_B_without_eq`);
* exposure is not sharing: the environment reading an object whose address
  the unit only cast to an integer breaks its contract
  (`envBad_exposed_unshared`);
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
  shares nothing (`lone_fragment_private`, `whole_pointer_reaches`);
* integer escapes: an integer passed to the environment, or stored in
  shared memory, shares the exposed live block whose address range
  contains it (`int_escape_shares`, `int_escape_outside`,
  `int_word_reaches`);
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
  refine Star.silent (.ret rfl) ?_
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

/-! ### NaN bits -/

/-- A quiet NaN, and the same with the sign bit set. -/
def nanA : BitVec 64 := 0x7FF8000000000000
def nanB : BitVec 64 := 0xFFF8000000000000

/-- A toy floating-point model in which `0 / 0` may yield either NaN
(constant folding picks `nanA`). The other results do not matter here. -/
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
  refine Star.silent (.ret rfl) ?_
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
  refine Star.silent (.ret rfl) ?_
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
  refine Star.silent (.ret rfl) ?_
  refine Star.event (.retOut (by simp) (.int .nil) (closure_empty)) ?_
  refine Star.event (.extRet .nil) ?_
  refine Star.silent .skipSeq ?_
  refine Star.silent (.ret rfl) ?_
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
  refine Star.silent (.loopT rfl (by decide)) ?_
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
  refine Star.silent (.loopT rfl (by decide)) ?_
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
  refine Star.silent (.ret rfl) ?_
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
  refine Star.silent (.load rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl (.ptrInts rfl (exposeFrags_noFrag rfl) rfl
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
  refine Star.silent (.ret rfl) ?_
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

/-! ### Exposure is not sharing -/

/-- The byte of `oneByte`, exposed (its address was cast to an integer by
the unit) but not shared with the environment. -/
def castByteBlk : Block := { oneByteBlk with shared := false }

def castByte : Mem := { blocks := fun b => if b = 0 then some castByteBlk else none, next := 1, clock := 1 }

/-- The environment guessing the address of an object whose address the
unit only cast to an integer breaks its contract. -/
theorem envBad_exposed_unshared : Mem.EnvBadAccess castByte [.read 8 5] :=
  .readBad fun b blk base h => by
    obtain ⟨hb, -, hs, -⟩ := h
    simp only [castByte] at hb; split at hb <;> cases hb
    simp [castByteBlk] at hs

theorem oneByte_sharedAt {a : Nat} {b : BlockId} {blk : Block} {base : Nat}
    (h : Mem.SharedAt oneByte a b blk base) : a = 8 ∧ b = 0 ∧ blk = oneByteBlk := by
  obtain ⟨hb, -, -, ha, h1, h2⟩ := h
  by_cases h0 : b = 0
  · subst h0; simp [oneByte] at hb; subst hb
    simp only [oneByteBlk, Option.some.injEq] at ha h1 h2; subst ha
    exact ⟨by omega, rfl, rfl⟩
  · simp [oneByte, h0] at hb

/-- A read of the shared byte that sees it, then a read outside shared
memory: a contract violation. -/
theorem envBad_after_match : Mem.EnvBadAccess oneByte [.read 8 5, .read 100 0] :=
  .read ⟨0, oneByteBlk, 8, ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩, Or.inl rfl⟩
    (.readBad fun _ _ _ h => by have := (oneByte_sharedAt h).1; omega)

/-- The environment writes 6 to the shared byte and then reads it back:
the read sees its own write (accesses are applied in order). -/
theorem read_after_write : ∃ m', Mem.EnvAccesses oneByte [.write 8 6, .read 8 6] m' :=
  ⟨_, .write (b := 0) (blk := oneByteBlk) (base := 8) ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
    (.read ⟨0, Mem.setBytes oneByteBlk 0 [.int 6], 8, ⟨by simp [Mem.update], rfl, rfl, rfl, by decide,
      by decide⟩, Or.inl (by simp [Mem.setBytes, oneByteBlk, Mem.intByte])⟩ .nil)⟩

/-- Before the write, reading 6 is impossible: the byte holds 5. -/
theorem no_read_before_write : ¬ ∃ m', Mem.EnvAccesses oneByte [.read 8 6, .write 8 6] m' := by
  rintro ⟨m', h⟩
  cases h with
  | read hr _ =>
    obtain ⟨b, blk, base, he, hv⟩ := hr
    obtain ⟨-, rfl, rfl⟩ := oneByte_sharedAt he
    obtain ⟨-, -, -, hbase, -, -⟩ := he
    simp [oneByteBlk] at hbase; subst hbase
    simp [oneByteBlk, Mem.intByte] at hv

/-- A read of the shared byte that disagrees with it, then a read outside
shared memory: no source step makes this response, neither a return nor a
contract violation. -/
theorem no_step_after_mismatch (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (x : Var)
    (k : Cont) (env : Locals) (v : BitVec 64) (s : State) :
    ¬ Step fm P genv (.wait [.pending x k env] oneByte) (some (.extRet v [.read 8 6, .read 100 0])) s := by
  have hbad : ¬ Mem.ReadOK oneByte 8 6 := by
    rintro ⟨b, blk, base, he, hv⟩
    obtain ⟨-, rfl, rfl⟩ := oneByte_sharedAt he
    obtain ⟨-, -, -, hbase, -, -⟩ := he
    simp [oneByte, oneByteBlk] at hbase; subst hbase
    simp [oneByteBlk, Mem.intByte] at hv
  intro h
  cases h with
  | extRet hr => cases hr with | read h _ => exact hbad h
  | envBad hv =>
    cases hv with
    | readBad h => exact h 0 oneByteBlk 8 ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
    | read h _ => exact hbad h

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
candidates: the environment may subtract one and read `A`'s last byte, or
dereference it and read `B`. -/
theorem amb_escape_both :
    Mem.Reachable ambMemLive [.ptr (.amb 0 1 0)] 0 ∧ Mem.Reachable ambMemLive [.ptr (.amb 0 1 0)] 1 :=
  ⟨⟨⟨_, rfl, rfl⟩, Or.inl ⟨_, List.mem_singleton_self _, Or.inl (Or.inr ⟨0, 1, 0, rfl, Or.inl rfl⟩)⟩⟩,
   ⟨⟨_, rfl, rfl⟩, Or.inl ⟨_, List.mem_singleton_self _, Or.inl (Or.inr ⟨0, 1, 0, rfl, Or.inr rfl⟩)⟩⟩⟩

/-! ### Sharing through memory needs a whole pointer -/

/-- A shared 8-byte block holding one fragment of a pointer to block 1 and
seven zero bytes. -/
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
  rintro ⟨-, ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hs, hi, hw⟩⟩
  · cases hv
  · by_cases h0 : b' = 0
    · subst h0; simp only [fragMem] at hb'; cases hb'
      have : i = 0 := by simp [loneFragBlk] at hi; omega
      subst this
      rcases hw with ⟨p, hw, -⟩ | ⟨ints, hw, -⟩
      · have : Mem.wholePtr (Mem.getBytes loneFragBlk 0 8) = none := by decide
        rw [this] at hw; cases hw
      · -- The fragment's block is unrevealed: the bytes spell no integer.
        simp [Mem.intBytes, Mem.getBytes, loneFragBlk, List.range, List.range.loop, Mem.intByte, Mem.norm,
          Mem.ptrAddr, fragMem, privBlk] at hw
    · by_cases h1 : b' = 1
      · subst h1; simp [fragMem] at hb'; subst hb'; simp [privBlk] at hs
      · simp [fragMem, h0, h1] at hb'

/-- With all eight fragments in order, block 1 is reachable. -/
theorem whole_pointer_reaches :
    Mem.Reachable (fragMem { loneFragBlk with contents := fun i => .frag (.blk 1 0) i }) [] 1 :=
  ⟨⟨_, rfl, rfl⟩, Or.inr ⟨0, _, 0, rfl, rfl, rfl, by decide, Or.inl ⟨.blk 1 0, by decide, Or.inl ⟨0, rfl⟩⟩⟩⟩

/-! ### Integer escapes -/

/-- Passing the integer 8 (the address of `castByte`'s byte, which the
unit cast to an integer, so exposed but not yet shared) to the
environment shares the byte: the exposure closure shares it, and the
environment may then read it. -/
theorem int_escape_reaches : Mem.Reachable castByte [.int 8] 0 :=
  ⟨⟨_, rfl, rfl⟩, Or.inl ⟨_, List.mem_singleton_self _, ⟨castByteBlk, 8, rfl, rfl, rfl, rfl, by decide, by decide⟩⟩⟩

theorem int_escape_shares :
    ∃ m', Mem.ExposeClosure [.int 8] castByte m' ∧ ∃ m'', Mem.EnvAccesses m' [.read 8 5] m'' := by
  refine ⟨_, .step (.mk int_escape_reaches rfl rfl (.mk (.known rfl rfl rfl) rfl)) (.done ?_),
    _, .read ⟨0, _, 8, ⟨by simp [Mem.update]; rfl, rfl, rfl, rfl, by decide, by decide⟩, Or.inl rfl⟩ .nil⟩
  intro b blk _ hb
  by_cases h0 : b = 0
  · subst h0; simp [Mem.update] at hb; subst hb; rfl
  · simp [Mem.update, castByte, h0] at hb

/-- An integer outside every exposed block's range shares nothing. -/
theorem int_escape_outside : ¬ Mem.Reachable castByte [.int 100] 0 := by
  rintro ⟨-, ⟨v, hv, hr⟩ | ⟨b', blk', i, hb', -, hs, -⟩⟩
  · simp only [List.mem_singleton] at hv; subst hv
    obtain ⟨blk, base, hb, -, -, ha, -, h2⟩ := hr
    simp [castByte] at hb; subst hb; simp [castByteBlk, oneByteBlk] at ha; subst ha
    simp [castByteBlk, oneByteBlk] at h2
  · by_cases h0 : b' = 0
    · subst h0; simp [castByte] at hb'; subst hb'; simp [castByteBlk] at hs
    · simp [castByte, h0] at hb'

/-- A shared word holding the integer 24, the address of an exposed
private 8-byte block (block 1): the block is reachable through it. -/
def intWordMem : Mem :=
  { blocks := fun b => if b = 0 then some { loneFragBlk with contents := fun i => .int ((Mem.bytesOf 24).getD i 0) }
      else if b = 1 then some { privBlk with addr := some 24, exposed := true } else none,
    next := 2, clock := 2 }

theorem int_word_reaches : Mem.Reachable intWordMem [] 1 :=
  ⟨⟨_, rfl, rfl⟩, Or.inr ⟨0, _, 0, rfl, rfl, rfl, by decide,
    Or.inr ⟨Mem.bytesOf 24, by decide, ⟨_, 24, rfl, rfl, rfl, rfl, by decide, by decide⟩⟩⟩⟩

/-! ### Objects that cannot be placed -/

/-- An object of `2 ^ 64 - 8` bytes has no placement at all (aligned,
nonzero, one past the end representable): allocating it is the explicit
"object too large to place" UB, and there is no `scope` step. -/
theorem scope_too_large (genv : String → Option BlockId) (x : Var) (body : Stmt) (env : Locals) :
    MemOpUndefined genv (.scope x (2 ^ 64 - 8) body) env Mem.empty := by
  refine ⟨by decide, ?_⟩
  rintro ⟨pl, hblk, -, -⟩
  obtain ⟨h8, hpos, hlt, -⟩ := hblk 0 _ rfl
  simp only [VerifiedCC.Spike.blockAlign] at h8 hlt
  omega

/-- An object of `2 ^ 64 - 16` bytes fits, at address 8. -/
theorem scope_largest_fits : ∃ pl, Mem.Consistent (Mem.empty.alloc (2 ^ 64 - 16)).1 pl :=
  ⟨fun _ => 8, consistent_of rfl (by place) (by place)⟩

end VerifiedCC.Spike.Examples
