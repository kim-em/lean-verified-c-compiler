/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsR2

/-!
# Regression tests of the C semantics: a call in over a live announcement, to a callable target (#645 PR C2)

`SemTestsStackOwn`'s call-in fixture has no callable target, so its
verdict could also come from the missing target. Here `h`
(`SemTestsR2.LH`) is callable at 64 beside the announced buffer at
`0x7f00`, so only the buffer stops the call (`callIn_callable_envWrong`),
and a call of the wrong shape over the same buffer is no violation
(`callIn_wrong_arity_no_violation`). After a callback returned, a
second call in over a buffer announced in its frame's bytes is the
environment's violation the same way (`reuse_callable_envWrong`). The fixtures live apart from
`SemTestsStackOwn` so that file does not import `SemTestsR2`, whose
proofs a mutation of the return rule breaks first, and it imports
neither, so a mutation of the call-in rule breaks this file first.
-/

namespace VerifiedCC.C.SemTestsStackOwnCall

open VerifiedCC.C

/-- An announced 16-byte buffer at `0x7f00`. -/
def bufBlk : Block :=
  { size := 16, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x7f00, exposed := true,
    born := 0, died := none, shared := true, owner := .envHeap, kind := .object true, ty := .unknown }

/-- A callable target for the same check: `h` (`SemTestsR2.LH`), shared
at 64, beside the buffer at `0x7f00`. Here only the buffer stops the
call, so the verdict cannot come from a missing target. -/
def hcBlk : Block := SemTests.blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true

def hcMem : Mem :=
  { blocks := fun b => if b = 0 then some hcBlk else if b = 1 then some bufBlk else none, next := 2,
    clock := 1, ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

theorem hcMem_block {b : BlockId} {blk : Block} (h : hcMem.blocks b = some blk) :
    (b = 0 ∧ blk = hcBlk) ∨ (b = 1 ∧ blk = bufBlk) := by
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
    Step.callIn (bs := []) trivial hcMem_target (by decide) .nil (.scalar rfl .nil) rfl .nil hcMem_below⟩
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
    · cases hcMem_target_eq ht; simp only [inShapes] at hp; split at hp <;> simp [SemTestsR2.hBody, AbiVal.shape] at hp

/-- A trace with a callback that has returned (synthetic: the verdicts
read only the log's held ranges, and the step's stack is empty). An
outer call `[0x7000, 0x9000)` waits on a call out with witness
`0x8000`, and the callback `[0x7000, 0x8000)` ran over the bytes of
the buffer at `0x7f00` and returned. -/
def reuseLog : List Event :=
  [.callIn 64 [] [] 0x7000 0x9000, .extCall "g" [] 0x8000, .callIn 64 [] [] 0x7000 0x8000, .retOut none fun _ => none]

/-- **A callback, then reuse of its addresses** (docs/design/CODE-MODELS.md,
section 10). The host announced the buffer at `0x7f00` after the first
callback returned. A second call in of the callable `h` over the same
addresses is the environment's violation and only that. With its top
at the buffer's start, it enters `h`. -/
theorem reuse_callable_envWrong :
    Step SemTestsR2.LH EnvSpec.any reuseLog (.wait [] hcMem) (some (.callIn 64 [] [] 0x7000 0x8000)) .envWrong ∧
      (∀ s, Step SemTestsR2.LH EnvSpec.any reuseLog (.wait [] hcMem) (some (.callIn 64 [] [] 0x7000 0x8000)) s →
        s = .envWrong) ∧
      Step SemTestsR2.LH EnvSpec.any reuseLog (.wait [] hcMem) (some (.callIn 64 [] [] 0x7000 0x7f00))
        (.stmt SemTestsR2.hBody.body (.endBlock [] .stop) (Act.start 0 SemTestsR2.hF SemTestsR2.hBody) [] hcMem) := by
  refine ⟨.envBad (.inr ⟨_, .nil, .inr ⟨0, SemTestsR2.hF, SemTestsR2.hBody, hcMem_target, by decide, rfl⟩,
      .inr (.inr (.inr hcMem_meets))⟩), fun s h => ?_,
    Step.callIn (bs := []) trivial hcMem_target (by decide) .nil (.scalar rfl .nil) rfl .nil hcMem_below⟩
  cases h
  all_goals try rfl
  case envPlaceUB => rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he; cases hf
  case callIn => rename_i hops hbr _; cases hops; exact absurd hcMem_meets hbr
  case callInVol => rename_i hops hbr _; cases hops; exact absurd hcMem_meets hbr
  case callInUB => rename_i hops hbr _; cases hops; exact absurd hcMem_meets hbr

end VerifiedCC.C.SemTestsStackOwnCall
