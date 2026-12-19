/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsR2

/-!
# Regression tests of the C semantics: the stack the units' calls hold (#645 PR C2)

The stack ranges of the calls in progress are read off the trace's
layout witnesses (`activeCalls`), and three caller behaviours are the
environment's violation (docs/design/CODE-MODELS.md, section 10, *The
caller's objects on the same stack*):

* (a) a call in while a live announcement meets the stack below its
  `top` (`Mem.EnvMeets`): `callIn_meets_below` (and the step:
  `callIn_meets_envBad` for the predicate, `callIn_callable_envWrong`
  for the step);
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
    born := 0, died := none, shared := true, owner := .envHeap, volatile := [] }

/-- A memory holding only the announced buffer at `a` (block 0). -/
def bufMem (a : Nat) : Mem :=
  { blocks := fun b => if b = 0 then some (bufBlk a) else none,
    next := 1, clock := 1, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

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

/-- A callable target for the same check: `h` (`SemTestsR2.LH`), shared
at 64, beside the buffer at `0x7f00`. Here only the buffer stops the
call, so the verdict cannot come from a missing target. -/
def hcBlk : Block := SemTests.blk0 1 1 (.function (some 0) "h") .unit (some 64) true

def hcMem : Mem :=
  { blocks := fun b => if b = 0 then some hcBlk else if b = 1 then some (bufBlk 0x7f00) else none, next := 2,
    clock := 1, ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem hcMem_block {b : BlockId} {blk : Block} (h : hcMem.blocks b = some blk) :
    (b = 0 ∧ blk = hcBlk) ∨ (b = 1 ∧ blk = bufBlk 0x7f00) := by
  by_cases h0 : b = 0
  · subst h0; simp [hcMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [hcMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [hcMem, h0, h1] at h

theorem hcMem_target : CallInTarget SemTestsR2.LH hcMem 64 0 SemTestsR2.hF SemTestsR2.hBody :=
  ⟨0, _, "h", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hcMem_meets : hcMem.EnvMeets 0x7000 0x8000 :=
  ⟨1, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem hcMem_below : ¬ hcMem.EnvMeets 0x7000 0x7f00 := by
  rintro ⟨b, blk, a, hb, -, ho, ha, -, -, h, -⟩
  rcases hcMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hcBlk, SemTests.blk0] at ho
  · simp [bufBlk] at ha; omega

/-- **The call in of a callable `h` whose stack meets the buffer is the
environment's violation and only that**; with its top at the buffer's
start it enters `h`. -/
theorem callIn_callable_envWrong :
    Step SemTestsR2.LH EnvSpec.any [] (.wait [] hcMem) (some (.callIn 64 [] [] 0x7000 0x8000)) .envWrong ∧
      (∀ s, Step SemTestsR2.LH EnvSpec.any [] (.wait [] hcMem) (some (.callIn 64 [] [] 0x7000 0x8000)) s →
        s = .envWrong) ∧
      Step SemTestsR2.LH EnvSpec.any [] (.wait [] hcMem) (some (.callIn 64 [] [] 0x7000 0x7f00))
        (.stmt SemTestsR2.hBody.body (.endBlock [] .stop) (Act.start 0 SemTestsR2.hF SemTestsR2.hBody) [] hcMem) := by
  refine ⟨.envBad (.inr ⟨_, .nil, .inr ⟨0, SemTestsR2.hF, SemTestsR2.hBody, hcMem_target, by decide, rfl⟩,
      .inr (.inr (.inr hcMem_meets))⟩), fun s h => ?_,
    Step.callIn (bs := []) trivial hcMem_target (by decide) .nil .nil rfl .nil hcMem_below⟩
  cases h
  all_goals try rfl
  case envPlaceUB => rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he; cases hf
  case callIn => rename_i hops hbr _; cases hops; exact absurd hcMem_meets hbr
  case callInVol => rename_i hops hbr _; cases hops; exact absurd hcMem_meets hbr
  case callInUB => rename_i hops hbr _; cases hops; exact absurd hcMem_meets hbr

open SemTests SemTestsR1 SemTestsR2 in
theorem hcMem_target_eq {m fa u d body} (h : CallInTarget SemTestsR2.LH m fa u d body) :
    body = SemTestsR2.hBody := by
  obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := h
  unfold Linked.funDefIn at hdef
  match u, hdef with
  | 0, h =>
    simp only [SemTestsR2.LH, List.getElem?_cons_zero, unitH] at h
    split at h
    · rename_i g hg
      simp only [List.find?] at hg
      split at hg
      · cases hg; simp [SemTestsR2.hF, fd] at h; exact h.2.symm
      · simp at hg
    · simp at h
  | n + 1, h => simp [SemTestsR2.LH] at h

/-- **The shape rule comes first.** A call in of `h` with one argument
(`h` has none), whose stack meets the live buffer, is no violation:
the response is impossible, so the breach cannot make it `envBad`. -/
theorem callIn_wrong_arity_no_violation :
    ¬ EnvViolation SemTestsR2.LH .any [] [] hcMem (.callIn 64 [.mk 32 0] [] 0x7000 0x8000) := by
  rintro (⟨-, hb⟩ | ⟨m₁, hops, hs, -⟩)
  · cases hb
  · cases hops
    rcases hs with hn | ⟨u, d, body, ht, -, hp⟩
    · exact hn ⟨_, _, _, hcMem_target⟩
    · cases hcMem_target_eq ht; simp [SemTestsR2.hBody] at hp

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
    next := 1, clock := 1, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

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
        (Mem.free (bufMem 0x7b00) 0 (bufBlk 0x7b00))) := by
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
witness, and the caller's frame above the call, are not held. -/
theorem area_above : ¬ EnvSpec.any.area nestLog 0x7b00 ∧ ¬ EnvSpec.any.area outLog 0x8000 := by
  refine ⟨?_, ?_⟩ <;> rintro (h | ⟨c, hc, hh⟩)
  · exact h
  · simp [nestLog, outLog, inLog, activeCalls, ActiveCall.next] at hc
    rcases hc with rfl | rfl <;> simp [ActiveCall.Holds] at hh
  · exact h
  · simp [outLog, inLog, activeCalls, ActiveCall.next] at hc
    subst hc; simp [ActiveCall.Holds] at hh

end VerifiedCC.C.SemTestsStackOwn
