/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: the stack the units' calls hold (#645 PR C2)

The stack ranges of the calls in progress are read off the trace's
layout witnesses (`activeCalls`), and three caller behaviours are the
environment's violation (docs/design/CODE-MODELS.md, section 10, *The
caller's objects on the same stack*):

* (a) a call in while a live announcement meets the stack below its
  `top` (`Mem.EnvMeets`): `callIn_meets_below` (and the step:
  `callIn_meets_envBad` for the predicate, and for the step
  `SemTestsStackOwnCall.callIn_callable_envWrong`, with a callable target;
* (b) a return from a call out that leaves an announcement in the stack
  below the call out's witness (`RetBreach`): `ret_breach_below`,
  `ret_breach_nested` (the predicate: `ret_breach_envBad`; the step:
  `ret_leak_step`, `ret_leak_only_envWrong`; while the
  same return with the buffer above the witness is no violation:
  `ret_above_no_violation`);
* (c) an announcement over the frames of a call in progress, between its
  pending call out's witness and its `top` (`EnvSpec.area`):
  `area_frames`, `alloc_frames_envBad`, `area_frames_nested`, and for a
  return, `exit` and `abort`, `alloc_frames_ret_envBad`,
  `alloc_frames_exit_abort`.

* (d) checks for the boundary fixtures of docs/design/CODE-MODELS.md,
  section 10, over synthetic histories:
  - a live buffer in the caller's red zone, under an otherwise valid
    return slot, meets the call's range, and the call in is a violation
    (`callIn_redZone_envBad`, with no callable target; with one,
    `SemTestsStackOwnCall.callIn_redZone_callable_envWrong`);
  - a buffer in a pending call out's argument window is not in the held
    area (`window_not_held`), and does not meet a callback's range below
    it (`window_callback_ok`). After the history `winLog`
    (`window_active`), a return that leaves the buffer live breaks the
    return (`window_ret_breach`, `window_ret_envBad`,
    `window_ret_only_envWrong`), and one whose `.free` ends it resumes
    (`window_ret_free_step`). With only the witness moved to the return
    slot's end, the same return resumes with the buffer live
    (`window_cutoff`, `window_cutoff_step`);
  - a callback's range is held while it runs and free once it returns
    (`reuse_held_then_free`), and a second call in over a buffer there
    meets it (`reuse_callIn_envBad`).

And one that is not: an announcement of the caller's own frame, above
the call's `top`, which meets neither the call's range nor the stack the
call holds (`callIn_above_ok`, `area_above`; and one below its low end,
`callIn_below_lo_ok`), nor a return's
(`ret_breach_above_witness`). `scripts/mutation_check.py` checks that
they reject their mutations.
-/

namespace VerifiedCC.C.SemTestsStackOwn

open VerifiedCC.C

/-- A link with no units. -/
def L0 : Linked := { target := .x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }

/-- An announced 16-byte buffer at `a`. -/
def bufBlk (a : Nat) : Block :=
  { size := 16, align := 1, contents := fun _ => .undef, alive := true, addr := some a, exposed := true,
    born := 0, died := none, shared := true, owner := .envHeap, kind := .object true, ty := .unknown }

/-- A memory holding only the announced buffer at `a` (block 0). -/
def bufMem (a : Nat) : Mem :=
  { blocks := fun b => if b = 0 then some (bufBlk a) else none,
    next := 1, clock := 1, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

/-- The trace of one call in, its stack `[0x7000, 0x8000)`. -/
def inLog : List Event := [.callIn 64 [] [] 0x7000 0x8000]

/-- ... and its call out, whose argument window ends at `0x7c00`. -/
def outLog : List Event := inLog ++ [.extCall "g" [] 0x7c00]

/-- ... and a callback from that call out, its top at `0x7a00`, and its
own call out, whose window ends at `0x7800`. -/
def nestLog : List Event := outLog ++ [.callIn 64 [] [] 0x7000 0x7a00, .extCall "g" [] 0x7800]

/-! ### (a) A call in with a live announcement below its top -/

/-- A buffer at `0x7f00` lies in a call's stack `[0x7000, 0x8000)`. -/
theorem callIn_meets_below : (bufMem 0x7f00).EnvMeets 0x7000 0x8000 :=
  ⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Buffers straddling either end meet it too. -/
theorem callIn_meets_ends :
    (bufMem 0x6ff8).EnvMeets 0x7000 0x8000 ∧ (bufMem 0x7ff8).EnvMeets 0x7000 0x8000 :=
  ⟨⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩,
    ⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩⟩

/-- So the call in is the environment's violation. -/
theorem callIn_meets_envBad :
    EnvViolation L0 .any [] [] (bufMem 0x7f00) (.callIn 64 [] [] 0x7000 0x8000) := by
  refine .inr ⟨_, .nil, .inl ?_, .inr (.inr (.inr callIn_meets_below))⟩
  rintro ⟨u, d, body, b, blk, f, hb, -, -, -, hk, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at hk
  · simp [bufMem, h0] at hb

/-- The caller's own buffer at `0x8000`, above the call's top, does not
meet it. -/
theorem callIn_above_ok : ¬ (bufMem 0x8000).EnvMeets 0x7000 0x8000 := by
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, h, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha; omega
  · simp [bufMem, h0] at hb

/-- A buffer ending at the call's low end, `[0x6ff0, 0x7000)`, does not
meet it either. -/
theorem callIn_below_lo_ok : ¬ (bufMem 0x6ff0).EnvMeets 0x7000 0x8000 := by
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, -, h⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha h; omega
  · simp [bufMem, h0] at hb

/-- An empty range meets nothing, not even a buffer around its address
(a call in with `lo = top`, or a call out with its witness at `lo`). -/
theorem empty_range_ok : ¬ (bufMem 0x6ff8).EnvMeets 0x7000 0x7000 := by
  rintro ⟨-, -, -, -, -, -, -, h, -⟩
  exact absurd h (by decide)

/-- A memory holding only `blk` (block 0). -/
def oneMem (blk : Block) : Mem :=
  { blocks := fun b => if b = 0 then some blk else none,
    next := 1, clock := 1, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

/-- Only the environment's announcements count: a unit's shared object
in the call's stack, and an empty announcement inside it, meet nothing. -/
theorem unit_and_empty_ok :
    ¬ (oneMem { bufBlk 0x7f00 with owner := .unit }).EnvMeets 0x7000 0x8000 ∧
      ¬ (oneMem { bufBlk 0x7f00 with size := 0 }).EnvMeets 0x7000 0x8000 := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨b, blk, a, hb, -, ho, -, -, hs, -⟩ <;> by_cases h0 : b = 0
  · subst h0; simp [oneMem] at hb; subst hb; simp at ho
  · simp [oneMem, h0] at hb
  · subst h0; simp [oneMem] at hb; subst hb; simp at hs
  · simp [oneMem, h0] at hb

/-- Reversed bounds are an empty range too. -/
theorem reversed_range_ok : ¬ (bufMem 0x6ffc).EnvMeets 0x7008 0x7000 := by
  rintro ⟨-, -, -, -, -, -, -, h, -⟩
  exact absurd h (by decide)

/-- A buffer that died does not meet the stack either. -/
theorem callIn_dead_ok : ¬ (Mem.free (bufMem 0x7f00) 0 (bufBlk 0x7f00)).EnvMeets 0x7000 0x8000 := by
  rintro ⟨b, blk, a, hb, hal, -⟩
  by_cases h0 : b = 0
  · subst h0; simp only [Mem.free, Mem.update, ite_eq_left] at hb; cases hb; simp at hal
  · simp [Mem.free, Mem.update, bufMem, h0] at hb

/-! ### (b) A return leaving an announcement below the call out's witness -/

/-- The calls in progress after the call out: one, waiting with the
witness `0x7c00`. -/
theorem active_out : activeCalls outLog = [⟨0x7000, 0x8000, some 0x7c00⟩] := rfl

/-- A buffer at `0x7b00`, below the witness, breaks the return. -/
theorem ret_breach_below : RetBreach outLog (bufMem 0x7b00) := by
  show (bufMem 0x7b00).EnvMeets 0x7000 0x7c00
  exact ⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- A turn of the environment's between the call out and the return
keeps the witness, and the breach with it. -/
theorem ret_breach_after_turn :
    activeCalls (outLog ++ [.envStep [.output 1 65]]) = [⟨0x7000, 0x8000, some 0x7c00⟩] ∧
      RetBreach (outLog ++ [.envStep [.output 1 65]]) (bufMem 0x7b00) :=
  ⟨rfl, ret_breach_below⟩

/-- One at `0x7c00`, in the window's end and above, does not. -/
theorem ret_breach_above_witness : ¬ RetBreach outLog (bufMem 0x7c00) := by
  show ¬ (bufMem 0x7c00).EnvMeets 0x7000 0x7c00
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, h, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha; omega
  · simp [bufMem, h0] at hb

/-- A buffer ending at the call's `lo`, `[0x6ff0, 0x7000)` (a heap
buffer below the stack, say), is no breach. -/
theorem ret_below_lo_ok : ¬ RetBreach outLog (bufMem 0x6ff0) := by
  show ¬ (bufMem 0x6ff0).EnvMeets 0x7000 0x7c00
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, -, h⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha h; omega
  · simp [bufMem, h0] at hb

/-- In the callback's call out, the innermost call is the callback: the
return judges the stack below its witness `0x7800`, so the host's buffer
at `0x7b00`, above the callback's top, is no breach there. -/
theorem ret_breach_nested : RetBreach nestLog (bufMem 0x7700) ∧ ¬ RetBreach nestLog (bufMem 0x7b00) := by
  refine ⟨⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩, ?_⟩
  show ¬ (bufMem 0x7b00).EnvMeets 0x7000 0x7800
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, h, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha; omega
  · simp [bufMem, h0] at hb

/-- A pending call of `g` returning `int`, in `SemTests.L2`. -/
def gFrame : Frame := .pending "g" [] [] SemTests.intTy (.hole []) .discard .stop SemTests.actA

/-- So the return, with the buffer below the witness, is the
environment's violation. -/
theorem ret_breach_envBad :
    EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x7b00) (.extRet (some (.mk 32 0)) []) :=
  ⟨rfl, .inr ⟨_, .nil, .inr (.inr (.inr ret_breach_below))⟩⟩

/-- ... and with the buffer at the witness it is not. -/
theorem ret_above_no_violation :
    ¬ EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x7c00) (.extRet (some (.mk 32 0)) []) := by
  rintro ⟨-, hb | ⟨m₁, hops, hno | hc | ⟨f, args, hist, rt, e', c', k', a, stk', heq, hno⟩ | hr⟩⟩
  · cases hb
  · exact hno "g" [] [] SemTests.intTy (.hole []) .discard .stop SemTests.actA [] rfl
  · exact hc trivial
  · cases hops; cases heq
    exact hno ⟨_, _, .val (.int (k := .int) (n := 4) (by decide) rfl rfl)⟩
  · cases hops; exact ret_breach_above_witness hr

/-- **The shape rule comes first on the return too.** A 64-bit result
for `g`'s `int`, with the buffer below the witness, is no violation. -/
theorem ret_wrong_width_no_violation :
    ¬ EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x7b00) (.extRet (some (.mk 64 0)) []) := by
  rintro ⟨hs, -⟩
  revert hs
  simp only [RetShape, gFrame]
  decide

/-- After the call returns, nothing is in progress: no return can break. -/
theorem active_returned : activeCalls (outLog ++ [.extRet none [], .retOut none fun _ => none]) = [] := rfl

/-- The callback's return (`.extRet`) ends its wait and keeps the outer call's. -/
theorem active_after_ret :
    activeCalls (nestLog ++ [.extRet none []]) = [⟨0x7000, 0x7a00, none⟩, ⟨0x7000, 0x8000, some 0x7c00⟩] := rfl

/-- The same return without the buffer's end steps to `envWrong`... -/
theorem ret_leak_step :
    Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x7b00)) (some (.extRet (some (.mk 32 0)) [])) .envWrong :=
  .envBad ret_breach_envBad

/-- ... and every step on it does: it neither resumes the caller nor is
undefined. -/
theorem ret_leak_only_envWrong (s : State)
    (h : Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x7b00)) (some (.extRet (some (.mk 32 0)) [])) s) :
    s = .envWrong := by
  cases h
  all_goals try rfl
  case extRet => rename_i hbr _ _ hops _; cases hops; exact absurd ret_breach_below hbr
  case extRetNoreturnUB => rename_i hbr _ _ hops _; cases hops; exact absurd ret_breach_below hbr
  case envPlaceUB => rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he; cases hf

/-- ... and the return that ends it (`.free`) resumes the caller: the
check reads the memory after the return's operations. -/
theorem ret_free_step :
    Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x7b00)) (some (.extRet (some (.mk 32 0)) [.free 0x7b00]))
      (.expr (.val (.int 0) (Footprint.settleCall [])) .discard .stop SemTests.actA []
        (Mem.free (bufMem 0x7b00) 0 (bufBlk 0x7b00)).popView) := by
  refine .extRet trivial (.free rfl rfl rfl rfl .nil) (.val (.int (k := .int) (n := 4) (by decide) rfl rfl)) .here ?_
  show ¬ (Mem.free (bufMem 0x7b00) 0 (bufBlk 0x7b00)).EnvMeets 0x7000 0x7c00
  rintro ⟨b, blk, a, hb, hal, -⟩
  by_cases h0 : b = 0
  · subst h0; simp only [Mem.free, Mem.update, ite_eq_left] at hb; cases hb; simp at hal
  · simp [Mem.free, Mem.update, bufMem, h0] at hb

/-- When the callback returns out, the outer call waits on with its
witness. -/
theorem active_callback_returned :
    activeCalls (nestLog ++ [.extRet none [], .retOut none fun _ => none]) = [⟨0x7000, 0x8000, some 0x7c00⟩] := rfl

/-! ### (c) An announcement over the frames of a call in progress -/

/-- During the call out, the call holds `[0x7c00, 0x8000)`. -/
theorem area_frames : EnvSpec.any.area outLog 0x7d00 :=
  .inr ⟨_, List.mem_singleton.2 rfl, by decide, by decide⟩

/-- So an announcement there, during the call out, is the environment's
violation, the call out pending. -/
theorem alloc_frames_envBad :
    EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x100) (.envStep [.alloc 0x7d00 16]) :=
  .inl (.allocBad (.inr (.inl ⟨0, by decide, area_frames⟩)))

/-- ... and it has no ordinary step. -/
theorem alloc_frames_no_step (m₁ : Mem) (stk : List Frame) :
    ¬ Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x100)) (some (.envStep [.alloc 0x7d00 16])) (.wait stk m₁) := by
  intro h
  cases h
  case envStep => rename_i hops; cases hops with | alloc _ hA => exact hA 0 (by decide) area_frames

/-- The same allocation carried by a well-shaped return from `g` is the
environment's violation too, and every step on it is `envWrong`: the
return's operations are judged over the same area. -/
theorem alloc_frames_ret_envBad :
    EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x100) (.extRet (some (.mk 32 0)) [.alloc 0x7d00 16]) :=
  ⟨rfl, .inl (.allocBad (.inr (.inl ⟨0, by decide, area_frames⟩)))⟩

theorem alloc_frames_ret_only_envWrong (s : State)
    (h : Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x100))
      (some (.extRet (some (.mk 32 0)) [.alloc 0x7d00 16])) s) : s = .envWrong := by
  cases h
  all_goals try rfl
  case extRet => rename_i _ _ _ hops _; cases hops with | alloc _ hA => exact absurd area_frames (hA 0 (by decide))
  case extRetNoreturnUB =>
    rename_i _ _ _ hops _; cases hops with | alloc _ hA => exact absurd area_frames (hA 0 (by decide))
  case envPlaceUB =>
    rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf
    exact absurd area_frames (‹∀ i, i < 16 → ¬ EnvSpec.any.area outLog (0x7d00 + i)› 0 (by decide))

/-- ... and so is one carried by `exit` or `abort`, which then do not end
the process. -/
theorem alloc_frames_exit_abort :
    EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x100) (.exit 0 [.alloc 0x7d00 16]) ∧
      EnvViolation SemTests.L2 .any outLog [gFrame] (bufMem 0x100) (.abort [.alloc 0x7d00 16]) ∧
      ¬ Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x100)) (some (.exit 0 [.alloc 0x7d00 16])) .halted ∧
      ¬ Step SemTests.L2 .any outLog (.wait [gFrame] (bufMem 0x100)) (some (.abort [.alloc 0x7d00 16])) .halted := by
  refine ⟨.inl (.allocBad (.inr (.inl ⟨0, by decide, area_frames⟩))),
    .inl (.allocBad (.inr (.inl ⟨0, by decide, area_frames⟩))), fun h => ?_, fun h => ?_⟩
  · cases h with
    | exit _ hops => cases hops with | alloc _ hA => exact absurd area_frames (hA 0 (by decide))
  · cases h with
    | abort _ hops => cases hops with | alloc _ hA => exact absurd area_frames (hA 0 (by decide))

/-- A call out of a closed program's `main`, with no call in before it,
is tracked by no call, so a buffer below its witness breaks nothing. -/
theorem startup_out_untracked :
    activeCalls [.extCall "g" [] 0x7c00] = [] ∧ ¬ RetBreach [.extCall "g" [] 0x7c00] (bufMem 0x7b00) :=
  ⟨rfl, fun h => h⟩

/-- The held stack starts at the witness itself, and the byte below it
is free. -/
theorem area_at_witness : EnvSpec.any.area outLog 0x7c00 ∧ ¬ EnvSpec.any.area outLog 0x7bff := by
  refine ⟨.inr ⟨_, List.mem_singleton.2 rfl, by decide, by decide⟩, ?_⟩
  rintro (h | ⟨c, hc, hh⟩)
  · exact h
  · simp [outLog, inLog, activeCalls, ActiveCall.next] at hc
    subst hc; simp [ActiveCall.Holds] at hh

/-- With the callback in progress, the outer call still holds its frames,
and the callback holds its own above its witness. -/
theorem area_frames_nested : EnvSpec.any.area nestLog 0x7d00 ∧ EnvSpec.any.area nestLog 0x7900 := by
  refine ⟨.inr ⟨⟨0x7000, 0x8000, some 0x7c00⟩, by simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next], by decide,
    by decide⟩, .inr ⟨⟨0x7000, 0x7a00, some 0x7800⟩, by simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next],
    by decide, by decide⟩⟩

/-- **A library's live frames during a callback** (#645 PR C2b), over a
synthetic event history (one pending frame stands for the chain: the
verdicts read only the log's held ranges). A
shared object's footprint leaves its stack out but for the 16 bytes
below it (`Target.OpenTests.footprint_lib_stack`); `EnvSpec.any`, whose
image area is empty, isolates the held-range check at these addresses.
While the callback waits on its own call out, an announcement over the
outer call's suspended frames, or over the callback's own, is the
environment's violation, and has no ordinary step; so is one that
starts in the host's stack between the two (`area_above`) and reaches
the outer call's held range by one byte, `[0x7bff, 0x7c01)`. -/
theorem alloc_nested_frames_envBad :
    EnvViolation SemTests.L2 .any nestLog [gFrame] (bufMem 0x100) (.envStep [.alloc 0x7d00 16]) ∧
      EnvViolation SemTests.L2 .any nestLog [gFrame] (bufMem 0x100) (.envStep [.alloc 0x7900 16]) ∧
      (∀ m₁ stk, ¬ Step SemTests.L2 .any nestLog (.wait [gFrame] (bufMem 0x100))
        (some (.envStep [.alloc 0x7d00 16])) (.wait stk m₁)) ∧
      (∀ m₁ stk, ¬ Step SemTests.L2 .any nestLog (.wait [gFrame] (bufMem 0x100))
        (some (.envStep [.alloc 0x7900 16])) (.wait stk m₁)) ∧
      EnvViolation SemTests.L2 .any nestLog [gFrame] (bufMem 0x100) (.envStep [.alloc 0x7bff 2]) ∧
      (∀ m₁ stk, ¬ Step SemTests.L2 .any nestLog (.wait [gFrame] (bufMem 0x100))
        (some (.envStep [.alloc 0x7bff 2])) (.wait stk m₁)) := by
  have h7c : EnvSpec.any.area nestLog 0x7c00 :=
    .inr ⟨⟨0x7000, 0x8000, some 0x7c00⟩, by simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next], by decide,
      by decide⟩
  refine ⟨.inl (.allocBad (.inr (.inl ⟨0, by decide, area_frames_nested.1⟩))),
    .inl (.allocBad (.inr (.inl ⟨0, by decide, area_frames_nested.2⟩))), fun m₁ stk h => ?_,
    fun m₁ stk h => ?_, .inl (.allocBad (.inr (.inl ⟨1, by decide, h7c⟩))), fun m₁ stk h => ?_⟩
  · cases h
    case envStep => rename_i hops; cases hops with | alloc _ hA => exact hA 0 (by decide) area_frames_nested.1
  · cases h
    case envStep => rename_i hops; cases hops with | alloc _ hA => exact hA 0 (by decide) area_frames_nested.2
  · cases h
    case envStep => rename_i hops; cases hops with | alloc _ hA => exact hA 1 (by decide) h7c

/-- ... the straddling announcement steps to `envWrong` (`Step.envBad`)... -/
theorem alloc_straddle_envWrong :
    Step SemTests.L2 .any nestLog (.wait [gFrame] (bufMem 0x100)) (some (.envStep [.alloc 0x7bff 2])) .envWrong :=
  .envBad alloc_nested_frames_envBad.2.2.2.2.1

/-- ... and every step on it is `envWrong`: no fallback (`.wrong`)
takes it either. -/
theorem alloc_straddle_only_envWrong (s : State)
    (h : Step SemTests.L2 .any nestLog (.wait [gFrame] (bufMem 0x100)) (some (.envStep [.alloc 0x7bff 2])) s) :
    s = .envWrong := by
  have h7c : EnvSpec.any.area nestLog 0x7c00 :=
    .inr ⟨⟨0x7000, 0x8000, some 0x7c00⟩, by simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next], by decide,
      by decide⟩
  cases h
  all_goals try rfl
  case envStep =>
    cases ‹Mem.EnvOps (EnvSpec.any.area nestLog) (bufMem 256) [EnvOp.alloc 31743 2] _› with
    | alloc _ hA => exact absurd h7c (hA 1 (by decide))
  case envPlaceUB =>
    rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he
    cases hf
    exact absurd h7c (‹∀ i, i < 2 → ¬ EnvSpec.any.area nestLog (0x7bff + i)› 1 (by decide))

/-- A running call holds its stack from its low end: `0x7100` is held
before the call out, free during it, and held again after its return
(`.extRet`). -/
theorem area_running :
    EnvSpec.any.area inLog 0x7100 ∧ ¬ EnvSpec.any.area outLog 0x7100 ∧
      EnvSpec.any.area (outLog ++ [.extRet none []]) 0x7100 := by
  refine ⟨.inr ⟨_, List.mem_singleton.2 rfl, by decide, by decide⟩, ?_,
    .inr ⟨⟨0x7000, 0x8000, none⟩, by simp [outLog, inLog, activeCalls, ActiveCall.next], by decide, by decide⟩⟩
  rintro (h | ⟨c, hc, hh⟩)
  · exact h
  · simp [outLog, inLog, activeCalls, ActiveCall.next] at hc
    subst hc; simp [ActiveCall.Holds] at hh

/-- The running call's endpoints: `lo` is held, `lo - 1` is not, `top - 1`
is held, `top` is not. -/
theorem area_running_ends :
    EnvSpec.any.area inLog 0x7000 ∧ ¬ EnvSpec.any.area inLog 0x6fff ∧
      EnvSpec.any.area inLog 0x7fff ∧ ¬ EnvSpec.any.area inLog 0x8000 := by
  refine ⟨.inr ⟨_, List.mem_singleton.2 rfl, by decide, by decide⟩, ?_,
    .inr ⟨_, List.mem_singleton.2 rfl, by decide, by decide⟩, ?_⟩ <;>
  · rintro (h | ⟨c, hc, hh⟩)
    · exact h
    · simp [inLog, activeCalls, ActiveCall.next] at hc
      subst hc; simp [ActiveCall.Holds] at hh

/-- The host's stack between the callback's top and the outer call's
witness (`0x7b00`, and `0x7bff`, the straddling announcement's first
byte), and the caller's frame above the call, are not held. -/
theorem area_above :
    ¬ EnvSpec.any.area nestLog 0x7b00 ∧ ¬ EnvSpec.any.area nestLog 0x7bff ∧
      ¬ EnvSpec.any.area outLog 0x8000 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro (h | ⟨c, hc, hh⟩)
  · exact h
  · simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next] at hc
    rcases hc with rfl | rfl <;> simp [ActiveCall.Holds] at hh
  · exact h
  · simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next] at hc
    rcases hc with rfl | rfl <;> simp [ActiveCall.Holds] at hh
  · exact h
  · simp [outLog, inLog, activeCalls, ActiveCall.next] at hc
    subst hc; simp [ActiveCall.Holds] at hh

/-! ### (d) The boundary fixtures of docs/design/CODE-MODELS.md, section 10 -/

/-- **A live buffer in the caller's red zone.** A call in whose top is
the caller's pre-call `%rsp`, `0x8000`, has its return slot at
`[0x7ff8, 0x8000)`. A live buffer at `[0x7f90, 0x7fa0)` is in the
128-byte red zone below `0x8000`, under the slot but not in it. The
machine places the slot geometrically, without consulting the live
allocations, though its `EnvMem` still keeps their bytes
(`Target.OpenTests.callIn_redZone_taken`). Here the buffer meets the
call's range, so the call in is the environment's violation. There is
no callable target at `64` in `L0`; the callable case is
`SemTestsStackOwnCall.callIn_redZone_callable_envWrong`. -/
theorem callIn_redZone_envBad :
    (bufMem 0x7f90).EnvMeets 0x7000 0x8000 ∧
      EnvViolation L0 .any [] [] (bufMem 0x7f90) (.callIn 64 [] [] 0x7000 0x8000) := by
  have hm : (bufMem 0x7f90).EnvMeets 0x7000 0x8000 :=
    ⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  refine ⟨hm, .inr ⟨_, .nil, .inl ?_, .inr (.inr (.inr hm))⟩⟩
  rintro ⟨u, d, body, b, blk, f, hb, -, -, -, hk, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at hk
  · simp [bufMem, h0] at hb

/-- **A buffer in a pending call out's argument window.** In the
synthetic `outLog` the call out's witness is `0x7c00`, which is
`rsp + 8 + argWindow` for a `%rsp` of `0x7b78`
(`Target.AbiTests.outWitness_stackArg_fixture`). Its outgoing argument
window `[0x7b80, 0x7c00)`, below the witness, is not held while the call
waits. So an announcement of `[0x7b80, 0x7b90)`, where a stack-passed
argument of such a call would lie (this `g` has none), passes the area
check. -/
theorem window_not_held : ∀ i, i < 16 → ¬ EnvSpec.any.area outLog (0x7b80 + i) := by
  intro i hi
  rintro (h | ⟨c, hc, hh⟩)
  · exact h
  · simp [outLog, inLog, activeCalls, ActiveCall.next] at hc
    subst hc; simp [ActiveCall.Holds] at hh; omega

/-- ... and does not meet the range of a callback below it, whose top is
`0x7a00` (the call-in premise `¬ EnvMeets`) ... -/
theorem window_callback_ok : ¬ (bufMem 0x7b80).EnvMeets 0x7000 0x7a00 := by
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, h, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha; omega
  · simp [bufMem, h0] at hb

/-- A synthetic history after the announcement and the callback.
`activeCalls` and `RetBreach` read it, not the frames (`gFrame`'s own
history is empty). The outer call waits again with its witness. -/
def winLog : List Event :=
  outLog ++ [.envStep [.alloc 0x7b80 16], .callIn 64 [] [] 0x7000 0x7a00, .retOut none fun _ => none]

theorem window_active : activeCalls winLog = [⟨0x7000, 0x8000, some 0x7c00⟩] := rfl

/-- ... and a return that leaves the announcement live breaks the
return ... -/
theorem window_ret_breach : RetBreach winLog (bufMem 0x7b80) := by
  show (bufMem 0x7b80).EnvMeets 0x7000 0x7c00
  exact ⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- ... so that return is the environment's violation, and every step on
it is `envWrong` ... -/
theorem window_ret_envBad :
    EnvViolation SemTests.L2 .any winLog [gFrame] (bufMem 0x7b80) (.extRet (some (.mk 32 0)) []) :=
  ⟨rfl, .inr ⟨_, .nil, .inr (.inr (.inr window_ret_breach))⟩⟩

theorem window_ret_only_envWrong (s : State)
    (h : Step SemTests.L2 .any winLog (.wait [gFrame] (bufMem 0x7b80)) (some (.extRet (some (.mk 32 0)) [])) s) :
    s = .envWrong := by
  cases h
  all_goals try rfl
  case extRet => rename_i hbr _ _ hops _; cases hops; exact absurd window_ret_breach hbr
  case extRetNoreturnUB => rename_i hbr _ _ hops _; cases hops; exact absurd window_ret_breach hbr
  case envPlaceUB => rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he; cases hf

/-- ... while the return that ends it (`.free`) resumes the caller. -/
theorem window_ret_free_step :
    Step SemTests.L2 .any winLog (.wait [gFrame] (bufMem 0x7b80)) (some (.extRet (some (.mk 32 0)) [.free 0x7b80]))
      (.expr (.val (.int 0) (Footprint.settleCall [])) .discard .stop SemTests.actA []
        (Mem.free (bufMem 0x7b80) 0 (bufBlk 0x7b80)).popView) := by
  refine .extRet trivial (.free rfl rfl rfl rfl .nil) (.val (.int (k := .int) (n := 4) (by decide) rfl rfl)) .here ?_
  show ¬ (Mem.free (bufMem 0x7b80) 0 (bufBlk 0x7b80)).EnvMeets 0x7000 0x7c00
  rintro ⟨b, blk, a, hb, hal, -⟩
  by_cases h0 : b = 0
  · subst h0; simp only [Mem.free, Mem.update, ite_eq_left] at hb; cases hb; simp at hal
  · simp [Mem.free, Mem.update, bufMem, h0] at hb

/-- **Only the window decides it.** With the witness at the return
slot's end, `rsp + 8` (`0x7b80`), instead of `rsp + 8 + argWindow`, the
buffer would start at the witness, not below it, and a return that
leaves it live would be no breach. Resumed code that makes another call
with stack arguments could then write them over a live buffer. -/
theorem window_cutoff : ¬ (bufMem 0x7b80).EnvMeets 0x7000 0x7b80 := by
  rintro ⟨b, blk, a, hb, -, -, ha, -, -, h, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha; omega
  · simp [bufMem, h0] at hb

/-- `winLog` with only the call out's witness changed, to the return
slot's end `0x7b80`. -/
def winLogShort : List Event :=
  [.callIn 64 [] [] 0x7000 0x8000, .extCall "g" [] 0x7b80, .envStep [.alloc 0x7b80 16],
    .callIn 64 [] [] 0x7000 0x7a00, .retOut none fun _ => none]

/-- ... under which the same return, the buffer still live, would be an
ordinary step that resumes the caller. -/
theorem window_cutoff_step :
    Step SemTests.L2 .any winLogShort (.wait [gFrame] (bufMem 0x7b80)) (some (.extRet (some (.mk 32 0)) []))
      (.expr (.val (.int 0) (Footprint.settleCall [])) .discard .stop SemTests.actA [] (bufMem 0x7b80).popView) :=
  .extRet trivial .nil (.val (.int (k := .int) (n := 4) (by decide) rfl rfl)) .here window_cutoff

/-- A synthetic history of a callback during `outLog`'s call out, with
the range `[0x7000, 0x7a00)`, while it runs ... -/
def cbRunLog : List Event := outLog ++ [.callIn 64 [] [] 0x7000 0x7a00]

/-- ... and after it returned. -/
def cbLog : List Event := cbRunLog ++ [.retOut none fun _ => none]

/-- **A callback, then reuse of its addresses.** While the callback runs,
its range `[lo, top)` is in the environment's forbidden area
(`EnvSpec.area`), `0x7900` among it. After it returns, the range leaves
the area, so an announcement of `[0x7900, 0x7910)` passes the area
check. -/
theorem reuse_held_then_free :
    EnvSpec.any.area cbRunLog 0x7900 ∧ ∀ i, i < 16 → ¬ EnvSpec.any.area cbLog (0x7900 + i) := by
  refine ⟨.inr ⟨⟨0x7000, 0x7a00, none⟩, by simp [cbRunLog, outLog, inLog, activeCalls, ActiveCall.next],
    by decide, by decide⟩, fun i hi => ?_⟩
  rintro (h | ⟨c, hc, hh⟩)
  · exact h
  · simp [cbLog, cbRunLog, outLog, inLog, activeCalls, ActiveCall.next] at hc
    subst hc; simp [ActiveCall.Holds] at hh; omega

/-- ... and a second callback over the same addresses, with that buffer
live, is the environment's violation (the step, with a callable target:
`SemTestsStackOwnCall.reuse_callable_envWrong`), while one whose top is
at the buffer's start does not meet it. -/
theorem reuse_callIn_envBad :
    EnvViolation L0 .any cbLog [] (bufMem 0x7900) (.callIn 64 [] [] 0x7000 0x7a00) ∧
      ¬ (bufMem 0x7900).EnvMeets 0x7000 0x7900 := by
  refine ⟨.inr ⟨_, .nil, .inl ?_, .inr (.inr (.inr
    ⟨0, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩))⟩, ?_⟩
  · rintro ⟨u, d, body, b, blk, f, hb, -, -, -, hk, -⟩
    by_cases h0 : b = 0
    · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at hk
    · simp [bufMem, h0] at hb
  · rintro ⟨b, blk, a, hb, -, -, ha, -, -, h, -⟩
    by_cases h0 : b = 0
    · subst h0; simp [bufMem] at hb; subst hb; simp [bufBlk] at ha; omega
    · simp [bufMem, h0] at hb

end VerifiedCC.C.SemTestsStackOwn
