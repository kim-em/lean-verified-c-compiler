/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Fixtures

/-!
# Codegen proof: the folded NaN through the x86 machine

The NaN fixture of `Spike/Examples.lean` (`nanProg`, `0.0 / 0.0` under the
toy model `nanFM`, which permits two NaNs) after constant propagation:
`ConstProp.transfProg nanFM nanProg` has folded the division to the bits
`nanA` (and the returned variable to the same constant), so no
floating-point operation remains (`nan_folded_noFop`) and the
code generator compiles it without scalar SSE. Its compiled run on the x86
machine, checked by `arun` and turned into a `Star` run by `arun_sound`
(through `fix_runs`), returns exactly `nanA`, nonzero payload `0xABCD` included
(`Examples.nan_payloads`): the pipeline preserves the bits constant folding
chose, payload and all (`nan_folded_runs`). Runtime floating-point
instructions remain outside the spike.

The NaN through memory (tenth review): `nanMemProg` produces the NaN,
stores its bits as a 64-bit integer into a stack object, reloads them with
a 64-bit integer load and returns the result. In the source (the Spike
semantics), whichever NaN the operation chose is returned exactly, through
the store and the reload (`nanMem_spike`, `nanMem_spike_a`,
`nanMem_spike_b`; PLAN.md, *Nondeterminism*: payloads are chosen at the
producing operation and then preserved exactly). Constant propagation folds
the operation and the stored value to `nanA` but not the reload
(`nanMem_folded_body`), so the returned value comes from memory; the folded
program returns `nanA` in the source (`nanMem_folded_spike`), and its
compiled code (integer `mov`s, no scalar SSE) returns exactly `nanA` on the
x86 machine (`nanMem_runs`).
-/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout)

/-- The NaN fixture after constant propagation. -/
def nanFolded : Prog := ConstProp.transfProg Examples.nanFM Examples.nanProg

/-- Folding left no floating-point operation: `main` is
`x = nanA; return nanA`. -/
theorem nan_folded_noFop : nanFolded.funcs.map (fun p => p.2.body) =
    [.seq (.assign "x" (.const Examples.nanA)) (.ret (.const Examples.nanA))] := by decide +kernel

theorem nan_compiles : (compile nanFolded (fun _ => none)).toBool = true := by decide +kernel

instance nanLayout : WellFormedLayout (fixOut nanFolded).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem nan_good : Good (fixImage nanFolded (fixOut nanFolded)) (fixOut nanFolded).code :=
  fix_good (fixOut_ok nan_compiles) (by decide) (by decide +kernel)

/-- **The compiled folded NaN fixture returns exactly `nanA`**, whose
payload is nonzero, so a payload-clearing regression would fail here. -/
theorem nan_folded_runs : ∃ t, Star (X64.lts (fixImage nanFolded (fixOut nanFolded)))
    (.wait tinyState []) [.callIn "main" [] [], .retOut Examples.nanA] t ∧
      (X64.lts (fixImage nanFolded (fixOut nanFolded))).final t :=
  fix_runs nan_good (n := 12) (sc := [callMain]) (by decide +kernel)

/-! ### The NaN through memory -/

/-- `double main(void) { uint64_t o[1]; double x = 0.0 / 0.0;
memcpy(o, &x, 8); uint64_t y = o[0]; return y; }` (bit patterns as
integers): the NaN's bits are stored and reloaded as a 64-bit integer. -/
def nanMemMain : Func :=
  { params := [], exported := true,
    body := .scope "o" 8 (.seq (.fop "x" .div (.const 0) (.const 0))
      (.seq (.store .i64 (.var "o") (.var "x")) (.seq (.load "y" .i64 (.var "o")) (.ret (.var "y"))))) }

def nanMemProg : Prog := { funcs := [("main", nanMemMain)], globals := [] }

theorem exposeFrags_ints {m : Mem} : ∀ bs : List (BitVec 8), Mem.ExposeFrags m (bs.map .int) m
  | [] => .nil
  | _ :: bs => .other (fun _ _ h => by cases h) (exposeFrags_ints bs)

theorem intBytes_ints {m : Mem} : ∀ bs : List (BitVec 8), Mem.intBytes m (bs.map .int) = some bs
  | [] => rfl
  | b :: bs => by
    have := intBytes_ints (m := m) bs
    simp only [Mem.intBytes] at this ⊢
    simp [List.mapM_cons, this, Mem.intByte]

/-- The integer bytes of `r`, read as a 64-bit integer, are `r`. -/
theorem decode_i64 (m : Mem) (r : BitVec 64) : Mem.Decode m .i64 ((Mem.bytesOf r).map .int) m (.int r) := by
  have := Mem.Decode.int (m := m) (c := .i64) (by decide) (exposeFrags_ints _) (intBytes_ints (Mem.bytesOf r))
  rwa [ofBytes_bytesOf] at this

theorem getBytes_setBytes_ints (blk : Block) (r : BitVec 64) :
    Mem.getBytes (Mem.setBytes blk 0 ((Mem.bytesOf r).map .int)) 0 Mem.Chunk.i64.size = (Mem.bytesOf r).map .int := by
  simp [Mem.getBytes, Mem.setBytes, Mem.bytesOf, Mem.Chunk.size, List.range_succ]

/-- The one-block memory of `nanMemMain`'s object can be placed. -/
theorem nanMem_placeable : ∃ pl, Mem.Consistent (Mem.empty.alloc 8).1 pl := by
  refine ⟨fun _ => 0x1FE8, Examples.consistent_of rfl ?_ ?_⟩
  · intro b blk hb
    by_cases h0 : b = 0
    · subst h0; simp [Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; simp [VerifiedCC.Spike.blockAlign]
    · simp [Mem.alloc, Mem.update, Mem.empty, h0] at hb
  · intro b b' blk blk' hne hb hb' _ _
    by_cases h0 : b = 0 <;> by_cases h0' : b' = 0 <;> simp_all [Mem.alloc, Mem.update, Mem.empty]

/-- **The source returns the NaN it produced, through memory.** For each
result `r` the operation may yield, storing `r` as an integer into the
object and reloading it returns exactly `r`. -/
theorem nanMem_spike (r : BitVec 64) (hr : Examples.nanFM.Permitted .div 0 0 r) :
    ∃ m, Star (lts Examples.nanFM nanMemProg fun _ => none) (.wait [] Mem.empty)
      [.callIn "main" [] [], .retOut r] (.wait [] m) := by
  apply Exists.intro
  refine Examples.Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Examples.Star.silent (.scope (by decide) nanMem_placeable) ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.fop rfl rfl hr) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.load (m' := ?mm) (v := .int r) rfl
    (.mk (.blk rfl rfl (Nat.le_refl _) (by decide)) rfl ?dec)) ?_
  case dec => rw [getBytes_setBytes_ints]; exact decode_i64 _ r
  case h =>
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
    refine Examples.Star.event (.retOut (by simp) (.int .nil) (Examples.closure_dead fun b blk hb => ?_)) (.refl _)
    by_cases h : b = 0
    · subst h; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, Mem.commit] at hb; rw [← hb]
    · simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, Mem.commit, h] at hb

/-- Both NaNs, nonzero payloads included, are returned in the source. -/
theorem nanMem_spike_a : ∃ m, Star (lts Examples.nanFM nanMemProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut Examples.nanA] (.wait [] m) := nanMem_spike _ (Or.inl (by decide))

theorem nanMem_spike_b : ∃ m, Star (lts Examples.nanFM nanMemProg fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut Examples.nanB] (.wait [] m) :=
  nanMem_spike _ (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- The fixture after constant propagation. -/
def nanMemF : Prog := ConstProp.transfProg Examples.nanFM nanMemProg

/-- Folding replaced the operation and the stored value by `nanA`; the
reload and the returned variable are left alone, so the value returned
comes from memory. -/
theorem nanMem_folded_body : nanMemF.funcs.map (fun p => p.2.body) =
    [.scope "o" 8 (.seq (.assign "x" (.const Examples.nanA))
      (.seq (.store .i64 (.var "o") (.const Examples.nanA))
      (.seq (.load "y" .i64 (.var "o")) (.ret (.var "y")))))] := by decide +kernel

/-- The folded program returns `nanA` in the source too. -/
theorem nanMem_folded_spike : ∃ m, Star (lts Examples.nanFM nanMemF fun _ => none) (.wait [] Mem.empty)
    [.callIn "main" [] [], .retOut Examples.nanA] (.wait [] m) := by
  apply Exists.intro
  refine Examples.Star.event (.callIn (by simp) rfl rfl rfl .nil) ?_
  refine Examples.Star.silent (.scope (by decide) nanMem_placeable) ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.assign rfl) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.store rfl rfl (.mk (.blk rfl rfl (by decide) (by decide)) rfl rfl)) ?_
  refine Examples.Star.silent .skipSeq ?_
  refine Examples.Star.silent .seq ?_
  refine Examples.Star.silent (.load (m' := ?mm) (v := .int Examples.nanA) rfl
    (.mk (.blk rfl rfl (Nat.le_refl _) (by decide)) rfl ?dec)) ?_
  case dec => rw [getBytes_setBytes_ints]; exact decode_i64 _ _
  case h =>
    refine Examples.Star.silent .skipSeq ?_
    refine Examples.Star.silent (.retTop rfl (by simp) (.int .nil)) ?_
    refine Examples.Star.event (.retOut (by simp) (.int .nil) (Examples.closure_dead fun b blk hb => ?_)) (.refl _)
    by_cases h : b = 0
    · subst h; simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, Mem.commit] at hb; rw [← hb]
    · simp [freeAll, Cont.scopes, Mem.free, Mem.update, Mem.alloc, Mem.empty, Mem.commit, h] at hb

theorem nanMem_compiles : (compile nanMemF (fun _ => none)).toBool = true := by decide +kernel

instance nanMemLayout : WellFormedLayout (fixOut nanMemF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

theorem nanMem_good : Good (fixImage nanMemF (fixOut nanMemF)) (fixOut nanMemF).code :=
  fix_good (fixOut_ok nanMem_compiles) (by decide) (by decide +kernel)

/-- **The compiled code returns the NaN's exact bits from memory.** The
x86 code stores `nanA` with an integer `mov` into the object, reloads it
with an integer `mov` and returns it: exactly `nanA`, nonzero payload
`0xABCD` included. -/
theorem nanMem_runs : ∃ t, Star (X64.lts (fixImage nanMemF (fixOut nanMemF)))
    (.wait tinyState []) [.callIn "main" [] [], .retOut Examples.nanA] t ∧
      (X64.lts (fixImage nanMemF (fixOut nanMemF))).final t :=
  fix_runs nanMem_good (n := 26) (sc := [callMain]) (by decide +kernel)

end VerifiedCC.Spike.CodegenProof
